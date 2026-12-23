/-
A storey whose loops are null-homotopic is carried into small balls.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Collapse.ArcUnion
import Canon.Lemmas.DiscEmbedding.Grope.Collapse.Squeeze
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.GraphIsotopy
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.StoreySqueeze.Track
import Canon.Lemmas.Port.Topology.SmallLoops

/-!
# Squeezing a storey into balls

Let finitely many disjoint compact path-connected sets, the components of a storey, lie in an
open set `W` of a manifold of dimension at least four, each squeezing onto an arc union whose
loops are null-homotopic in `W`; such a graph is connected, as a squeeze keeps it fixed. Then one
ambient isotopy with compact support in `W` carries each set into the ball prescribed for it: the vertices of the arcs are pushed along
paths which agree with one another up to homotopy, then the arcs follow homotopies rel ends, and
the squeeze is carried out first.

## Main results

* `DiscEmbedding.SqueezesOnto.exists_isIsotopicToIdIn`: a squeeze as an isotopy.
* `DiscEmbedding.exists_isotopy_arcs_mapsTo`: graphs go into balls.
* `DiscEmbedding.exists_isotopy_mapsTo_balls`: the storey goes into the balls.
* `DiscEmbedding.exists_isotopy_mapsTo_balls_of_pieces`: the same for collapsible pieces whose
  loops die.
-/

open Set Function Filter Metric Module
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace DiscEmbedding

/-- An arc between two points is homotopic to the paths which its tracks and short paths give. -/
private theorem homotopic_of_tracks {X : Type*} [TopologicalSpace X] {u w b u' w' : X}
    {γ : Path u w} {γ' : Path u' w'} {T : Path u u'} {T' : Path w w'} {β : Path u' b}
    {β' : Path w' b} {P : Path u b} {P' : Path w b} (hn : (γ.trans T').Homotopic (T.trans γ'))
    (hu : (T.trans β).Homotopic P) (hw : (T'.trans β').Homotopic P')
    (hP : (γ.trans P').Homotopic P) : γ'.Homotopic (β.trans β'.symm) := by
  rw [← Path.Homotopic.Quotient.eq] at hn hu hw hP ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hn hu hw hP ⊢
  rw [← hw, ← Path.Homotopic.Quotient.trans_assoc, hn, ← hu,
    Path.Homotopic.Quotient.trans_assoc] at hP
  have h := congrArg
    (fun q => Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk T).symm q) hP
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h
  rw [← h, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

/-- In a set whose loops die, two paths followed by any path differ by nothing. -/
private theorem homotopic_trans_of_null {X : Type*} [TopologicalSpace X] {S : Set X} {u w v : ↥S}
    {b : X} (hnull : ∀ (x : ↥S) (γ : Path x x),
      (γ.map continuous_subtype_val).Homotopic (Path.refl _))
    (γ : Path u w) (q : Path w v) (q' : Path u v) (P : Path (v : X) b) :
    ((γ.map continuous_subtype_val).trans ((q.map continuous_subtype_val).trans P)).Homotopic
      ((q'.map continuous_subtype_val).trans P) := by
  have h := hnull u ((γ.trans q).trans q'.symm)
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  simp only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl] at h ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc]
  refine congrArg (fun q => Path.Homotopic.Quotient.trans q (Path.Homotopic.Quotient.mk P)) ?_
  have h' := congrArg (fun r => Path.Homotopic.Quotient.trans r
    (Path.Homotopic.Quotient.mk (q'.map continuous_subtype_val))) h
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using h'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] {W : Set M}

/-- A squeeze of a compact set, supported in `W`, is the end of an isotopy inside `W`. -/
theorem SqueezesOnto.exists_isIsotopicToIdIn {K L U : Set M} (hsq : SqueezesOnto 𝓘(ℝ, E) K L)
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) (hLK : L ⊆ K) (hU : IsOpen U) (hLU : L ⊆ U) :
    ∃ h, Canon.IsIsotopicToIdIn 𝓘(ℝ, E) W h ∧ MapsTo h K U ∧ EqOn h id L := by
  obtain ⟨ψ, hψ, h0, ⟨C, -, hCW, hfix⟩, hmap⟩ := hsq U hU hLU W hW (sdiff_subset.trans hKW)
  have hmem : ∀ t, ∀ x ∈ W, ψ t x ∈ W := fun t x hx => by
    by_contra hn
    have e : ψ t x = x := (ψ t).injective (hfix t _ fun h => hn (hCW h).1)
    exact hn (by rwa [e])
  obtain ⟨h, hh, hmove⟩ := HandleCalculus.Isotopy.exists_isIsotopicToIdIn_of_family
    (I' := 𝓘(ℝ, E)) isOpen_univ (F := fun p : ℝ × M => ψ p.1 p.2) hψ.contMDiffOn hK (subset_univ K)
    (fun t _ => (ψ t).injective.injOn)
    (fun t _ x _ => ((ψ t).mfderivToContinuousLinearEquiv (by simp) x).injective) hW
    fun t _ x hx => hmem t x (hKW hx)
  simp only [h0] at hmove
  exact ⟨h, hh, fun x hx => hmove x hx ▸ hmap hx, fun x hx =>
    (hmove x (hLK hx)).trans (hfix 1 x fun h => (hCW h).2 hx)⟩

/-- **Graphs go into balls.**  Finitely many families of arcs with disjoint insides, the `k`-th
in the path-connected part `K k` of `W` whose loops are null-homotopic in `W`, the parts
disjoint, are carried by one isotopy inside `W` into given disjoint open sets which are joined to
them in `W`. -/
theorem exists_isotopy_arcs_mapsTo (hdim : 3 < finrank ℝ E) (hW : IsOpen W) {κ : Type*}
    [Finite κ] {K B : κ → Set M} (hKd : Pairwise (Disjoint on K))
    (hKW : ∀ k, K k ⊆ W) (hKc : ∀ k, IsPathConnected (K k))
    (hnull : ∀ k (x : ↥((Subtype.val : ↥W → M) ⁻¹' K k)) (γ : Path x x),
      (γ.map continuous_subtype_val).Homotopic (Path.refl _))
    {n : κ → ℕ} {γ : ∀ k, Fin (n k) → ℝ → M} (hγ : ∀ k j, IsGoodArc (E := E) W ∅ (γ k j))
    (hγd : ∀ k, Pairwise fun i j => Disjoint (γ k i '' Ioo 0 1) (γ k j '' Icc 0 1))
    (hγK : ∀ k j, ∀ s ∈ Icc (0 : ℝ) 1, γ k j s ∈ K k)
    (hB : ∀ k, IsOpen (B k)) (hBd : Pairwise (Disjoint on B))
    (hjoin : ∀ k, ∃ x ∈ K k, ∃ b ∈ B k, JoinedIn W x b) :
    ∃ h, Canon.IsIsotopicToIdIn 𝓘(ℝ, E) W h ∧
      ∀ k j, MapsTo (h ∘ γ k j) (Icc 0 1) (B k) := by
  classical
  cases nonempty_fintype κ
  choose x₀ hx₀ b hb hjoined using hjoin
  let S : κ → Set ↥W := fun k => Subtype.val ⁻¹' K k
  have hSc : ∀ k, PathConnectedSpace ↥(S k) := fun k =>
    isPathConnected_iff_pathConnectedSpace.1 ((hKc k).preimage_coe (hKW k))
  -- the vertices
  let V : ∀ k, Set ↥(S k) := fun k => {v | ∃ j, (v : M) = γ k j 0 ∨ (v : M) = γ k j 1}
  have hVfin : ∀ k, (V k).Finite := fun k => by
    refine ((finite_range fun j => γ k j 0).union (finite_range fun j => γ k j 1)).preimage
      ((Subtype.val_injective.comp Subtype.val_injective).injOn) |>.subset ?_
    rintro v ⟨j, hv | hv⟩
    · exact Or.inl ⟨j, hv.symm⟩
    · exact Or.inr ⟨j, hv.symm⟩
  have : ∀ k, Finite ↥(V k) := fun k => (hVfin k).to_subtype
  let pt : (Σ k, ↥(V k)) → ↥W := fun i => i.2.1.1
  have hpt : Injective pt := by
    rintro ⟨k, v⟩ ⟨l, w⟩ he
    have he' : (v.1.1 : ↥W) = w.1.1 := he
    obtain rfl : k = l := by_contra fun hne =>
      disjoint_left.1 (hKd hne) v.1.2 (show (v.1.1 : M) ∈ K l by rw [he']; exact w.1.2)
    exact congrArg (Sigma.mk k) (Subtype.ext (Subtype.ext he'))
  let a₀ : ∀ k, ↥(S k) := fun k => ⟨⟨x₀ k, hKW k (hx₀ k)⟩, hx₀ k⟩
  let P₀ : ∀ k, Path (a₀ k : ↥W) ⟨b k, (hjoined k).target_mem⟩ := fun k =>
    { toFun := fun t => ⟨(hjoined k).somePath t, (hjoined k).somePath_mem t⟩
      continuous_toFun := (hjoined k).somePath.continuous.subtype_mk _
      source' := Subtype.ext (hjoined k).somePath.source
      target' := Subtype.ext (hjoined k).somePath.target }
  let q : ∀ k (v : ↥(S k)), Path v (a₀ k) := fun k v => PathConnectedSpace.somePath v (a₀ k)
  obtain ⟨g₁, g, Hm, hg₁, hgg₁, hβ⟩ := exists_isotopy_tracks (E := E)
    (one_lt_two.trans (by omega)) hW hpt
    (fun i => ((q i.1 i.2.1).map continuous_subtype_val).trans (P₀ i.1))
    (O := fun i => Subtype.val ⁻¹' B i.1)
    fun i => ((hB i.1).preimage continuous_subtype_val).mem_nhds (hb i.1)
  choose β hβB hβT using hβ
  -- the arcs after the push, and their homotopies
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩
  let e₀ : ∀ i : Σ k, Fin (n k), ↥(V i.1) := fun i =>
    ⟨⟨⟨γ i.1 i.2 0, hKW i.1 (hγK _ _ _ h01.1)⟩, hγK _ _ _ h01.1⟩, i.2, Or.inl rfl⟩
  let e₁ : ∀ i : Σ k, Fin (n k), ↥(V i.1) := fun i =>
    ⟨⟨⟨γ i.1 i.2 1, hKW i.1 (hγK _ _ _ h01.2)⟩, hγK _ _ _ h01.2⟩, i.2, Or.inr rfl⟩
  let arc : ∀ i : Σ k, Fin (n k), Path (e₀ i).1 (e₁ i).1 := fun i =>
    { toFun := fun t => ⟨⟨γ i.1 i.2 t, hKW i.1 (hγK _ _ _ t.2)⟩, hγK _ _ _ t.2⟩
      continuous_toFun := (((hγ i.1 i.2).contMDiff.continuous.comp
        continuous_subtype_val).subtype_mk _).subtype_mk _
      source' := rfl
      target' := rfl }
  let δ : ∀ i : Σ k, Fin (n k), Path (g (e₀ i).1.1) (g (e₁ i).1.1) := fun i =>
    (β ⟨i.1, e₀ i⟩).trans (β ⟨i.1, e₁ i⟩).symm
  have hhom : ∀ i : Σ k, Fin (n k),
      (((arc i).map continuous_subtype_val).map g.continuous).Homotopic (δ i) := fun i =>
    homotopic_of_tracks
      (show (((arc i).map continuous_subtype_val).trans (Hm.evalAt (e₁ i).1.1)).Homotopic
          ((Hm.evalAt (e₀ i).1.1).trans (((arc i).map continuous_subtype_val).map g.continuous)) from
        Path.Homotopic.map_trans_evalAt Hm ((arc i).map continuous_subtype_val))
      (hβT ⟨i.1, e₀ i⟩)
      (hβT ⟨i.1, e₁ i⟩) (homotopic_trans_of_null (hnull i.1) _ _ _ _)
  let G := fun i => (hhom i).some
  let H : (Σ k, Fin (n k)) → ℝ × ℝ → M := fun i p =>
    G i (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one p.2)
  have hdisj : Pairwise fun i j : Σ k, Fin (n k) =>
      Disjoint ((g₁ ∘ γ i.1 i.2) '' Ioo 0 1) ((g₁ ∘ γ j.1 j.2) '' Icc 0 1) := by
    rintro ⟨k, i⟩ ⟨l, j⟩ hne
    rw [image_comp, image_comp, disjoint_image_iff hg₁.bijective.1]
    rcases eq_or_ne k l with rfl | hkl
    · exact hγd k fun h => hne (congrArg _ h)
    · exact (hKd hkl).mono (image_subset_iff.2 fun s hs => hγK k i s (Ioo_subset_Icc_self hs))
        (image_subset_iff.2 fun s hs => hγK l j s hs)
  obtain ⟨g₂, hg₂, hg₂B, hg₂e⟩ := exists_isotopy_mapsTo (E := E) hdim hW
    (γ := fun i : Σ k, Fin (n k) => g₁ ∘ γ i.1 i.2)
    (fun i => (hγ i.1 i.2).comp (by rwa [sdiff_empty])) hdisj (H := H)
    (fun i => (continuous_subtype_val.comp ((G i).continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd)))).continuousOn)
    (fun i s hs => by
      simp only [H, projIcc_left, projIcc_of_mem zero_le_one hs]
      rw [show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, (G i).apply_zero]
      exact hgg₁ _)
    (fun i t _ => by
      constructor
      · simp only [H, projIcc_left]
        rw [show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, (G i).source]
        exact hgg₁ _
      · simp only [H, projIcc_right]
        rw [show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl, (G i).target]
        exact hgg₁ _)
    (fun i p _ => Subtype.prop _) (isOpen_iUnion hB) fun i s hs => by
      simp only [H, projIcc_right, projIcc_of_mem zero_le_one hs]
      rw [show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl, (G i).apply_one]
      refine mem_iUnion.2 ⟨i.1, ?_⟩
      have hr : δ i ⟨s, hs⟩ ∈ range (δ i) := mem_range_self _
      rw [Path.trans_range, Path.symm_range] at hr
      exact hr.elim (fun h => hβB _ h) fun h => hβB _ h
  refine ⟨g₂ ∘ g₁, hg₂.comp hg₁, fun k j => ?_⟩
  have hc : IsPreconnected ((g₂ ∘ g₁ ∘ γ k j) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (hg₂.contMDiff.continuous.comp (hg₁.contMDiff.continuous.comp
      (hγ k j).contMDiff.continuous)).continuousOn
  have hcov : (g₂ ∘ g₁ ∘ γ k j) '' Icc 0 1 ⊆ B k ∪ ⋃ l ∈ ({k}ᶜ : Set κ), B l := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hg₂B ⟨k, j⟩ hz)
    rcases eq_or_ne l k with rfl | hlk
    · exact Or.inl hl
    · exact Or.inr (mem_iUnion₂.2 ⟨l, hlk, hl⟩)
  refine image_subset_iff.1 (hc.subset_left_of_subset_union (hB k)
    (isOpen_biUnion fun l _ => hB l)
    (disjoint_iUnion₂_right.2 fun l hl => hBd (Ne.symm hl)) hcov
    ⟨_, mem_image_of_mem _ h01.1, ?_⟩)
  show g₂ ((g₁ ∘ γ k j) 0) ∈ B k
  rw [(hg₂e ⟨k, j⟩).1]
  have h := hβB ⟨k, e₀ ⟨k, j⟩⟩ ⟨0, (β ⟨k, e₀ ⟨k, j⟩⟩).source⟩
  rwa [mem_preimage, hgg₁] at h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [SigmaCompactSpace M] in
/-- A connected union of finitely many paths is path connected. -/
private theorem isPathConnected_iUnion_image {n : ℕ} {γ : Fin n → ℝ → M}
    (hγ : ∀ j, Continuous (γ j)) (hne : (⋃ j, γ j '' Icc 0 1).Nonempty)
    (hc : IsPreconnected (⋃ j, γ j '' Icc 0 1)) : IsPathConnected (⋃ j, γ j '' Icc 0 1) := by
  classical
  set L := ⋃ j, γ j '' Icc 0 1
  have hpc : ∀ j, IsPathConnected (γ j '' Icc 0 1) := fun j =>
    ((convex_Icc 0 1).isPathConnected (nonempty_Icc.2 zero_le_one)).image (hγ j)
  have hcl : ∀ p : Fin n → Prop, IsClosed (⋃ (j) (_ : p j), γ j '' Icc 0 1) := fun p =>
    (toFinite {j | p j}).isClosed_biUnion fun j _ => (isCompact_Icc.image (hγ j)).isClosed
  obtain ⟨x, hx⟩ := hne
  let p : Fin n → Prop := fun j => ∀ y ∈ γ j '' Icc 0 1, JoinedIn L x y
  have hp : ∀ j, ∀ y ∈ γ j '' Icc 0 1, JoinedIn L x y → p j := fun j y hy hxy z hz =>
    hxy.trans (((hpc j).joinedIn y hy z hz).mono (subset_iUnion (fun j => γ j '' Icc 0 1) j))
  refine ⟨x, hx, fun {y} hy => ?_⟩
  have hsub := (isPreconnected_iff_subset_of_fully_disjoint_closed
    (isClosed_iUnion_of_finite fun j => (isCompact_Icc.image (hγ j)).isClosed)).1 hc
    _ _ (hcl p) (hcl fun j => ¬ p j) (iUnion_subset fun j z hz => (em (p j)).imp
      (fun h => mem_iUnion₂.2 ⟨j, h, hz⟩) fun h => mem_iUnion₂.2 ⟨j, h, hz⟩)
    (disjoint_left.2 fun z hz hz' => by
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz
      obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hz'
      exact hl (hp l z hzl (hi z hzi)))
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  rcases hsub with h | h
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (h hy)
    exact hi y hyi
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (h hx)
    exact absurd (hp i x hxi (JoinedIn.refl hx)) hi

/-- **A storey goes into balls.**  Finitely many disjoint compact path-connected subsets of an
open set `W`, each squeezing onto an arc union of more than one point whose loops are
null-homotopic in `W`, are carried into given disjoint open sets by one isotopy inside `W`, as
soon as each is joined in `W` to its open set. -/
theorem exists_isotopy_mapsTo_balls (hdim : 3 < finrank ℝ E) (hW : IsOpen W) {κ : Type*}
    [Finite κ] {K L B : κ → Set M} (hK : ∀ k, IsCompact (K k)) (hKd : Pairwise (Disjoint on K))
    (hKW : ∀ k, K k ⊆ W) (hKc : ∀ k, IsPathConnected (K k))
    (hsq : ∀ k, SqueezesOnto 𝓘(ℝ, E) (K k) (L k)) (hLK : ∀ k, L k ⊆ K k)
    (hL : ∀ k, IsArcUnion 𝓘(ℝ, E) (L k)) (hLn : ∀ k, (L k).Nontrivial)
    (hnull : ∀ k (x : ↥((Subtype.val : ↥W → M) ⁻¹' L k)) (γ : Path x x),
      (γ.map continuous_subtype_val).Homotopic (Path.refl _))
    (hB : ∀ k, IsOpen (B k)) (hBd : Pairwise (Disjoint on B))
    (hjoin : ∀ k, ∃ x ∈ K k, ∃ b ∈ B k, JoinedIn W x b) :
    ∃ h, Canon.IsIsotopicToIdIn 𝓘(ℝ, E) W h ∧ ∀ k, MapsTo h (K k) (B k) := by
  classical
  cases nonempty_fintype κ
  choose V n γ hV hγs hreg hends hVd hinj hγd hLA using fun k => (hL k).exists_graph
  have hLp : ∀ k, IsPreconnected (L k) := fun k =>
    (hsq k).isPreconnected (hLK k) (hL k).isCompact (hKc k).isConnected.isPreconnected
  -- a vertex on no arc would be the whole target
  have hLeq : ∀ k, L k = ⋃ j, γ k j '' Icc 0 1 := fun k => by
    refine Subset.antisymm ?_ ((hLA k).symm ▸ subset_union_right)
    by_contra hne
    obtain ⟨v, hv, hvn⟩ := not_subset.1 hne
    obtain ⟨y, hy, hyv⟩ := (hLn k).exists_ne v
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed (hL k).isCompact.isClosed).1
      (hLp k) {v} ((V k \ {v}) ∪ ⋃ j, γ k j '' Icc 0 1) isClosed_singleton
      (((hV k).subset sdiff_subset).isClosed.union (isClosed_iUnion_of_finite fun j =>
        (isCompact_Icc.image (hγs k j).continuous).isClosed))
      (fun z hz => by
        rcases eq_or_ne z v with rfl | hzv
        · exact Or.inl rfl
        · exact Or.inr ((hLA k ▸ hz).imp_left fun h => ⟨h, hzv⟩))
      (disjoint_singleton_left.2 fun h => h.elim (fun h => h.2 rfl) hvn) with h | h
    · exact hyv (h hy)
    · exact (h hv).elim (fun h => h.2 rfl) hvn
  have hγK : ∀ k j, ∀ s ∈ Icc (0 : ℝ) 1, γ k j s ∈ L k := fun k j s hs =>
    hLeq k ▸ mem_iUnion.2 ⟨j, mem_image_of_mem _ hs⟩
  have hLc : ∀ k, IsPathConnected (L k) := fun k => by
    rw [hLeq k]
    exact isPathConnected_iUnion_image (fun j => (hγs k j).continuous)
      (hLeq k ▸ (hLn k).nonempty) (hLeq k ▸ hLp k)
  have hγ : ∀ k j, IsGoodArc (E := E) W ∅ (γ k j) := fun k j => ⟨hγs k j, hreg k j, hinj k j,
    fun s hs => ⟨hKW k (hLK k (hγK k j s (Ioo_subset_Icc_self hs))), notMem_empty _⟩⟩
  obtain ⟨g, hg, hgB⟩ := exists_isotopy_arcs_mapsTo hdim hW
    (fun k l hkl => (hKd hkl).mono (hLK k) (hLK l)) (fun k => (hLK k).trans (hKW k)) hLc hnull hγ
    hγd hγK hB hBd fun k => by
      obtain ⟨x, hx, b, hb, hxb⟩ := hjoin k
      obtain ⟨l, hl⟩ := (hLn k).nonempty
      exact ⟨l, hl, b, hb, (((hKc k).joinedIn l (hLK k hl) x hx).mono (hKW k)).trans hxb⟩
  -- the squeeze comes first
  have hLU : ⋃ k ∈ (Finset.univ : Finset κ), L k ⊆ g ⁻¹' ⋃ k, B k := by
    refine iUnion₂_subset fun k _ => ?_
    rw [hLeq k]
    exact iUnion_subset fun j =>
      image_subset_iff.2 fun s hs => mem_iUnion.2 ⟨k, hgB k j hs⟩
  obtain ⟨g₀, hg₀, hg₀U, hg₀L⟩ :=
    (SqueezesOnto.biUnion Finset.univ (fun k _ => hsq k) (fun k _ => hLK k)
      (fun k _ => (hK k).isClosed) fun k _ l _ hkl => (hKd hkl).mono_left sdiff_subset)
      |>.exists_isIsotopicToIdIn hW (Finset.univ.finite_toSet.isCompact_biUnion fun k _ => hK k)
        (iUnion₂_subset fun k _ => hKW k) (iUnion₂_mono fun k _ => hLK k)
        ((isOpen_iUnion hB).preimage hg.contMDiff.continuous) hLU
  refine ⟨g ∘ g₀, hg.comp hg₀, fun k => ?_⟩
  -- a vertex of the component ends in its ball
  obtain ⟨j⟩ : Nonempty (Fin (n k)) := by
    obtain ⟨l, hl⟩ := (hLn k).nonempty
    obtain ⟨j, -⟩ := mem_iUnion.1 (hLeq k ▸ hl)
    exact ⟨j⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hv : g (g₀ (γ k j 0)) ∈ B k := by
    rw [hg₀L (mem_iUnion₂.2 ⟨k, Finset.mem_univ k,
      hLeq k ▸ mem_iUnion.2 ⟨j, mem_image_of_mem _ h0⟩⟩), id_eq]
    exact hgB k j h0
  have hpre : IsPreconnected ((g ∘ g₀) '' K k) := (hKc k).isConnected.isPreconnected.image _
    (hg.contMDiff.continuous.comp hg₀.contMDiff.continuous).continuousOn
  have hcov : (g ∘ g₀) '' K k ⊆ B k ∪ ⋃ l ∈ ({k}ᶜ : Set κ), B l := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hg₀U (mem_iUnion₂.2 ⟨k, Finset.mem_univ k, hz⟩))
    rcases eq_or_ne l k with rfl | hlk
    · exact Or.inl hl
    · exact Or.inr (mem_iUnion₂.2 ⟨l, hlk, hl⟩)
  exact image_subset_iff.1 (hpre.subset_left_of_subset_union (hB k)
    (isOpen_biUnion fun l _ => hB l)
    (disjoint_iUnion₂_right.2 fun l hl => hBd (Ne.symm hl)) hcov
    ⟨_, mem_image_of_mem _ (hLK k (hγK k j 0 h0)), hv⟩)

/-- **Collapsible pieces whose loops die go into balls.**  The storey form: each component is
graph collapsible from a set with two points, and its loops are null-homotopic in `W`. -/
theorem exists_isotopy_mapsTo_balls_of_pieces (hdim : 3 < finrank ℝ E) (hW : IsOpen W)
    {κ : Type*} [Finite κ] {K R B : κ → Set M} (hKd : Pairwise (Disjoint on K))
    (hKW : ∀ k, K k ⊆ W) (hpiece : ∀ k, LoopNullPiece (Subtype.val ⁻¹' K k : Set ↥W))
    (hcol : ∀ k, IsGraphCollapsible 𝓘(ℝ, E) (K k) (R k)) (hR : ∀ k, (R k).Nontrivial)
    (hB : ∀ k, IsOpen (B k)) (hBd : Pairwise (Disjoint on B))
    (hjoin : ∀ k, ∃ x ∈ K k, ∃ b ∈ B k, JoinedIn W x b) :
    ∃ h, Canon.IsIsotopicToIdIn 𝓘(ℝ, E) W h ∧ ∀ k, MapsTo h (K k) (B k) := by
  have hval : ∀ k, Subtype.val '' (Subtype.val ⁻¹' K k : Set ↥W) = K k := fun k => by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 (hKW k)]
  choose a ha b hb hab using hR
  choose L hL hLK hFL hsq using fun k => hcol k {a k, b k} (by simp)
    (insert_subset (ha k) (singleton_subset_iff.2 (hb k)))
  exact exists_isotopy_mapsTo_balls hdim hW
    (fun k => hval k ▸ (hpiece k).isCompact.image continuous_subtype_val) hKd hKW
    (fun k => hval k ▸ (hpiece k).isPathConnected.image continuous_subtype_val) hsq hLK hL
    (fun k => ⟨a k, hFL k (Or.inl rfl), b k, hFL k (Or.inr rfl), hab k⟩)
    (fun k x γ => (hpiece k).homotopic (fun t => hLK k (γ t).2) fun _ => hLK k x.2) hB hBd hjoin

end DiscEmbedding
