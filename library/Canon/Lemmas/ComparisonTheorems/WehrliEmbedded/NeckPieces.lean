/-
The components of a surface whose neck is cut, and of a surface with a sphere in a window.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Evaluation

/-!
# Cutting a neck, component by component

In a window a surface is a neck, and a second surface consists of two caps there and agrees with the
first elsewhere.  Then the component of the neck becomes the components of the two caps, which may
be the same, and the other components stay.  The Euler characteristic grows by two.  The surfaces
may have a boundary.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_pieces_of_surgery`: the components.
* `ComparisonTheorems.WehrliEmbedded.exists_pieces_of_core`: the components and their Euler
  characteristics.
* `ComparisonTheorems.WehrliEmbedded.exists_pieces_of_neck`: the components and their Euler
  characteristics, for a neck in a window.
* `ComparisonTheorems.WehrliEmbedded.pieces_of_sphere`: a sphere in a window is a component.
-/

open Set AlgebraicTopology Topology FurtherNotions

namespace ComparisonTheorems.WehrliEmbedded

section Surgery

variable {E : Type*} [TopologicalSpace E] {F F' W B D₀ D₁ : Set E}

/-- Different components of a set are disjoint. -/
theorem disjoint_of_mem_pieces {K L : Set E} (hK : K ∈ pieces F) (hL : L ∈ pieces F) (h : K ≠ L) :
    Disjoint K L := by
  obtain ⟨x, -, rfl⟩ := hK
  obtain ⟨y, -, rfl⟩ := hL
  exact disjoint_left.2 fun z hx hy =>
    h ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)

/-- A closed connected set is a component of its union with a disjoint closed set. -/
theorem pieces_union_of_mem {K R : Set E} (hK : IsClosed K) (hR : IsClosed R) (hd : Disjoint K R)
    (hn : IsConnected K) : pieces (K ∪ R) = insert K (pieces R) := by
  rw [pieces_union hK hR hd, pieces_of_isConnected hn, singleton_union]

/-- **Surgery on the components.**  Two closed sets agree outside a closed set `B`, and in an open
set `W` around it the first is connected and the second has two connected parts.  Then the component
`K` of the first one in `W` is replaced by the components of the two parts. -/
theorem exists_pieces_of_surgery [LocallyConnectedSpace F] [LocallyConnectedSpace F']
    (hF : IsClosed F) (hF' : IsClosed F') (hB : IsClosed B) (hBW : B ⊆ W) (hout : F \ B = F' \ B)
    (hA : IsConnected (F ∩ W)) (hD : F' ∩ W = D₀ ∪ D₁) (hD₀ : IsConnected D₀)
    (hD₁ : IsConnected D₁) :
    ∃ K ∈ pieces F, ∃ L₀ ∈ pieces F', ∃ L₁ ∈ pieces F', F ∩ W ⊆ K ∧ D₀ ⊆ L₀ ∧ D₁ ⊆ L₁ ∧
      pieces F \ {K} = pieces F' \ {L₀, L₁} ∧ K \ B = (L₀ ∪ L₁) \ B := by
  obtain ⟨x, hxF, hxW⟩ := hA.nonempty
  obtain ⟨p, hp⟩ := hD₀.nonempty
  obtain ⟨q, hq⟩ := hD₁.nonempty
  -- the component with the neck, and the rest
  set K := connectedComponentIn F x
  have hK : K ∈ pieces F := mem_image_of_mem _ hxF
  have hKF : K ⊆ F := connectedComponentIn_subset F x
  have hKc := isClosed_of_mem_pieces hF hK
  have hKn : IsConnected K := isConnected_connectedComponentIn_iff.2 hxF
  have hRc := isClosed_sdiff_of_mem_pieces hF hK
  set R := F \ K
  have hAK : F ∩ W ⊆ K := hA.isPreconnected.subset_connectedComponentIn ⟨hxF, hxW⟩ inter_subset_left
  have hRW : Disjoint R W := disjoint_left.2 fun y hy hyW => hy.2 (hAK ⟨hy.1, hyW⟩)
  have hRB : Disjoint R B := hRW.mono_right hBW
  have hRF' : R ⊆ F' := fun y hy => (hout.le ⟨hy.1, fun h => hRB.le_bot ⟨hy, h⟩⟩).1
  have hDF' : D₀ ∪ D₁ ⊆ F' := hD.ge.trans inter_subset_left
  have hpF : p ∈ F' := hDF' (Or.inl hp)
  have hqF : q ∈ F' := hDF' (Or.inr hq)
  set L₀ := connectedComponentIn F' p
  set L₁ := connectedComponentIn F' q
  have hL₀ : L₀ ∈ pieces F' := mem_image_of_mem _ hpF
  have hL₁ : L₁ ∈ pieces F' := mem_image_of_mem _ hqF
  have hDL₀ : D₀ ⊆ L₀ :=
    hD₀.isPreconnected.subset_connectedComponentIn hp (subset_union_left.trans hDF')
  have hDL₁ : D₁ ⊆ L₁ :=
    hD₁.isPreconnected.subset_connectedComponentIn hq (subset_union_right.trans hDF')
  -- the rest `R` is closed and open in the second set
  set K' := F' \ R
  have hK'e : K' = F' ∩ (B ∪ K) := by
    ext y
    refine and_congr_right fun hy => ⟨fun h => ?_, fun h h' => ?_⟩
    · by_cases hyB : y ∈ B
      · exact Or.inl hyB
      · exact Or.inr (by_contra fun hyK => h ⟨(hout.ge ⟨hy, hyB⟩).1, hyK⟩)
    · exact h.elim (fun h => hRB.le_bot ⟨h', h⟩) h'.2
  have hK'c : IsClosed K' := hK'e ▸ hF'.inter (hB.union hKc)
  have hFU : F = K ∪ R := (union_sdiff_cancel hKF).symm
  have hFU' : F' = K' ∪ R := (sdiff_union_of_subset hRF').symm
  have hKR : Disjoint K R := disjoint_sdiff_right
  have hK'R : Disjoint K' R := disjoint_sdiff_left
  have hPF : pieces F = insert K (pieces R) := by
    rw [hFU, pieces_union_of_mem hKc hRc hKR hKn]
  have hPF' : pieces F' = pieces K' ∪ pieces R := by
    conv_lhs => rw [hFU']
    exact pieces_union hK'c hRc hK'R
  -- every component of `K'` meets the open set
  have hmeet : ∀ L ∈ pieces K', L = L₀ ∨ L = L₁ := by
    intro L hL
    have hLF' : L ∈ pieces F' := hPF'.ge (Or.inl hL)
    have hLK' := subset_of_mem_pieces hL
    by_cases hLW : Disjoint L W
    · exfalso
      obtain ⟨y, hy⟩ := nonempty_of_mem_pieces hL
      have hc := isClosed_sdiff_of_mem_pieces hF' hLF'
      have hyB : y ∉ B := fun h => hLW.le_bot ⟨hy, hBW h⟩
      have hyK : y ∈ K := by
        have := hK'e.le (hLK' hy)
        exact this.2.resolve_left hyB
      have hcov : K ⊆ L ∪ (F' \ L ∪ B) := fun z hz => by
        by_cases hzB : z ∈ B
        · exact Or.inr (Or.inr hzB)
        · by_cases hzL : z ∈ L
          · exact Or.inl hzL
          · exact Or.inr (Or.inl ⟨(hout.le ⟨hKF hz, hzB⟩).1, hzL⟩)
      have hdis : K ∩ (L ∩ (F' \ L ∪ B)) = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_union, mem_sdiff, mem_empty_iff_false, iff_false]
        rintro ⟨-, hzL, h | h⟩
        · exact h.2 hzL
        · exact hLW.le_bot ⟨hzL, hBW h⟩
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hKn.isPreconnected L _
        (isClosed_of_mem_pieces hF' hLF') (hc.union hB) hcov hdis with h | h
      · exact hLW.le_bot ⟨h (hAK ⟨hxF, hxW⟩), hxW⟩
      · exact (h hyK).elim (fun h => h.2 hy) hyB
    · obtain ⟨y, hy, hyW⟩ := not_disjoint_iff.1 hLW
      obtain ⟨z, hz, rfl⟩ := hLF'
      have hLy : connectedComponentIn F' z = connectedComponentIn F' y := connectedComponentIn_eq hy
      refine (hD.le ⟨connectedComponentIn_subset _ _ hy, hyW⟩).imp (fun h => ?_) fun h => ?_
      · exact hLy.trans (connectedComponentIn_eq (hDL₀ h)).symm
      · exact hLy.trans (connectedComponentIn_eq (hDL₁ h)).symm
  have hWK' : ∀ {L}, L ∈ pieces F' → (L ∩ W).Nonempty → L ∈ pieces K' := by
    rintro L hL ⟨y, hy, hyW⟩
    exact (hPF'.le hL).resolve_right fun h => hRW.le_bot ⟨subset_of_mem_pieces h hy, hyW⟩
  have hpW : p ∈ W := (hD.ge (Or.inl hp)).2
  have hqW : q ∈ W := (hD.ge (Or.inr hq)).2
  have hL₀K := hWK' hL₀ ⟨p, hDL₀ hp, hpW⟩
  have hL₁K := hWK' hL₁ ⟨q, hDL₁ hq, hqW⟩
  have hPK' : pieces K' = {L₀, L₁} := by
    ext L
    exact ⟨fun h => hmeet L h, by rintro (rfl | rfl); exacts [hL₀K, hL₁K]⟩
  have hK'L : K' = L₀ ∪ L₁ := by
    refine Subset.antisymm (fun y hy => ?_)
      (union_subset (subset_of_mem_pieces hL₀K) (subset_of_mem_pieces hL₁K))
    have h1 := hmeet _ (mem_image_of_mem (connectedComponentIn K') hy)
    have h2 := mem_connectedComponentIn hy
    exact h1.imp (fun h => h.le h2) fun h => h.le h2
  refine ⟨K, hK, L₀, hL₀, L₁, hL₁, hAK, hDL₀, hDL₁, ?_, ?_⟩
  · have h1 : K ∉ pieces R := fun h => by
      obtain ⟨y, hy⟩ := hKn.nonempty
      exact hKR.le_bot ⟨hy, subset_of_mem_pieces h hy⟩
    rw [hPF, hPF', hPK', insert_sdiff_self_of_notMem h1, union_sdiff_left]
    refine (sdiff_eq_left.2 ?_).symm
    rw [← hPK']
    exact disjoint_pieces hK'R.symm
  · rw [← hK'L]
    ext y
    constructor
    · rintro ⟨hy, hyB⟩
      exact ⟨⟨(hout.le ⟨hKF hy, hyB⟩).1, fun h => h.2 hy⟩, hyB⟩
    · rintro ⟨⟨hy, hyR⟩, hyB⟩
      exact ⟨by_contra fun h => hyR ⟨(hout.ge ⟨hy, hyB⟩).1, h⟩, hyB⟩

end Surgery

section Euler

variable {E : Type} [TopologicalSpace E] {K L L₀ L₁ : Set E}

/-- If the union of two disjoint closed sets has homology of finite type, so has each of them. -/
theorem isHomologyFinite_left_of_union (hK : IsClosed K) (hL : IsClosed L) (hd : Disjoint K L)
    {N : ℕ} (h : IsHomologyFinite ↥(K ∪ L) N) : IsHomologyFinite K N := by
  have e1 : (K ∪ L) ∩ Lᶜ = K := by
    rw [← sdiff_eq, union_sdiff_right, hd.sdiff_eq_left]
  have e2 : (K ∪ L) ∩ Lᶜ ∩ Kᶜ = ∅ := by rw [e1, inter_compl_self]
  have fI : IsHomologyFinite ↥((K ∪ L) ∩ Lᶜ ∩ Kᶜ) 0 := by
    rw [e2]
    exact isHomologyFinite_of_isEmpty
  have := isHomologyFinite_inter_left hL.isOpen_compl hK.isOpen_compl
    (fun x _ => (em (x ∈ L)).elim (fun h => Or.inr fun h' => hd.le_bot ⟨h', h⟩) Or.inl) h
    (fI.mono (Nat.zero_le N))
  rwa [e1] at this

/-- **Surgery on the components, with Euler characteristics.**  If in the open set `W` the Euler
characteristic grows by two, so it does for the component `K` when it is replaced by the components
`L₀` and `L₁`, which may be the same one. -/
theorem exists_pieces_of_core {F F' W B D₀ D₁ : Set E} [LocallyConnectedSpace F]
    [LocallyConnectedSpace F'] (hF : IsClosed F) (hF' : IsClosed F') (hW : IsOpen W)
    (hB : IsClosed B) (hBW : B ⊆ W) (hout : F \ B = F' \ B) (hA : IsConnected (F ∩ W))
    (hD : F' ∩ W = D₀ ∪ D₁) (hD₀ : IsConnected D₀) (hD₁ : IsConnected D₁) {n : ℕ}
    (fA : IsHomologyFinite ↥(F ∩ W) n) (fD : IsHomologyFinite ↥(F' ∩ W) n)
    (fI : IsHomologyFinite ↥(F ∩ Bᶜ ∩ W) n)
    (hχ : eulerCharacteristic ↥(F' ∩ W) = eulerCharacteristic ↥(F ∩ W) + 2) :
    ∃ K ∈ pieces F, ∃ L₀ ∈ pieces F', ∃ L₁ ∈ pieces F', F ∩ W ⊆ K ∧ D₀ ⊆ L₀ ∧ D₁ ⊆ L₁ ∧
      pieces F \ {K} = pieces F' \ {L₀, L₁} ∧ K \ B = (L₀ ∪ L₁) \ B ∧
      ∀ N, IsHomologyFinite K N → (∃ N', IsHomologyFinite L₀ N' ∧ IsHomologyFinite L₁ N') ∧
        eulerCharacteristic K + 2 = if L₀ = L₁ then eulerCharacteristic L₀ else
          eulerCharacteristic L₀ + eulerCharacteristic L₁ := by
  obtain ⟨K, hK, L₀, hL₀, L₁, hL₁, hAK, h₀, h₁, hP, hKL⟩ :=
    exists_pieces_of_surgery hF hF' hB hBW hout hA hD hD₀ hD₁
  have hL : L₀ ∪ L₁ ⊆ F' := union_subset (subset_of_mem_pieces hL₀) (subset_of_mem_pieces hL₁)
  have hKW : K ∩ W = F ∩ W :=
    (inter_subset_inter_left _ (subset_of_mem_pieces hK)).antisymm fun x hx => ⟨hAK hx, hx.2⟩
  have hLW : (L₀ ∪ L₁) ∩ W = F' ∩ W :=
    (inter_subset_inter_left _ hL).antisymm fun x hx =>
      ⟨(hD.le hx).imp (fun h => h₀ h) fun h => h₁ h, hx.2⟩
  have hKI : K ∩ Bᶜ ∩ W = F ∩ Bᶜ ∩ W := by
    rw [inter_right_comm, hKW, inter_right_comm]
  refine ⟨K, hK, L₀, hL₀, L₁, hL₁, hAK, h₀, h₁, hP, hKL, fun N fK => ?_⟩
  have hc₀ := isClosed_of_mem_pieces hF' hL₀
  have hc₁ := isClosed_of_mem_pieces hF' hL₁
  have hχL := eulerCharacteristic_eq_add_two hW hB hBW hKL fK (by rwa [hKW]) (by rwa [hLW])
    (by rwa [hKI]) (by rwa [hKW, hLW])
  have hcov : ∀ A : Set E, A ⊆ Bᶜ ∪ W := fun A x _ =>
    (em (x ∈ B)).elim (fun h => Or.inr (hBW h)) Or.inl
  have hE : K ∩ Bᶜ = (L₀ ∪ L₁) ∩ Bᶜ := by rw [← sdiff_eq, ← sdiff_eq, hKL]
  have fI' : IsHomologyFinite ↥(K ∩ Bᶜ ∩ W) (N + n) := by
    rw [hKI]
    exact fI.mono (by omega)
  have fO := isHomologyFinite_inter_left hB.isOpen_compl hW (hcov K) (fK.mono (by omega)) fI'
  have fL := (isHomologyFinite_of_isOpen hB.isOpen_compl hW (hcov (L₀ ∪ L₁)) (hE ▸ fO)
    (by rw [hLW]; exact fD.mono (by omega)) (hE ▸ fI')).1
  by_cases h01 : L₀ = L₁
  · subst h01
    rw [union_self] at fL hχL
    exact ⟨⟨_, fL, fL⟩, by rw [if_pos rfl, hχL]⟩
  · have hd : Disjoint L₀ L₁ := disjoint_of_mem_pieces hL₀ hL₁ h01
    have f₀ := isHomologyFinite_left_of_union hc₀ hc₁ hd fL
    have f₁ := isHomologyFinite_left_of_union hc₁ hc₀ hd.symm (union_comm L₀ L₁ ▸ fL)
    exact ⟨⟨_, f₀, f₁⟩, by
      rw [if_neg h01, ← hχL, eulerCharacteristic_union_of_isClosed hc₀ hc₁ hd f₀ f₁]⟩

end Euler

open FurtherNotions.AnnularCobordism

variable {F F' : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ}

/-- **Cutting a neck in a window.**  The component `K` of the neck is replaced by the components
`L₀` and `L₁` of the upper and of the lower cap, which may be the same one, and the Euler
characteristic grows by two. -/
theorem exists_pieces_of_neck [LocallyConnectedSpace F] [LocallyConnectedSpace F']
    (hF : IsClosed F) (hF' : IsClosed F') (he : IsOpenEmbedding e) (h : e ⁻¹' F = neck)
    (h' : e ⁻¹' F' = caps) (hout : F \ range e = F' \ range e) :
    ∃ K ∈ pieces F, ∃ L₀ ∈ pieces F', ∃ L₁ ∈ pieces F', e '' neck ⊆ K ∧
      e '' (caps ∩ {q | 0 < q.2}) ⊆ L₀ ∧ e '' (caps ∩ {q | q.2 < 0}) ⊆ L₁ ∧
      pieces F \ {K} = pieces F' \ {L₀, L₁} ∧ K \ range e = (L₀ ∪ L₁) \ range e ∧
      ∀ N, IsHomologyFinite K N → (∃ N', IsHomologyFinite L₀ N' ∧ IsHomologyFinite L₁ N') ∧
        eulerCharacteristic K + 2 = if L₀ = L₁ then eulerCharacteristic L₀ else
          eulerCharacteristic L₀ + eulerCharacteristic L₁ := by
  have i : F ∩ range e = e '' neck := by rw [← h, image_preimage_eq_inter_range]
  have i' : F' ∩ range e = e '' caps := by rw [← h', image_preimage_eq_inter_range]
  obtain ⟨B, hBe, hB, hout', fA, fD, fI, hχ⟩ := exists_isCompact_core he h h' hout
  obtain ⟨K, hK, L₀, hL₀, L₁, hL₁, hAK, hD₀, hD₁, hP, hKL, hN⟩ := exists_pieces_of_core hF hF'
    he.isOpen_range hB.isClosed hBe hout' (i ▸ isConnected_neck.image e he.continuous.continuousOn)
    (D₀ := e '' (caps ∩ {q | 0 < q.2})) (D₁ := e '' (caps ∩ {q | q.2 < 0}))
    (by rw [i', ← image_union, ← caps_eq_union])
    (isConnected_upperCap.image e he.continuous.continuousOn)
    (isConnected_lowerCap.image e he.continuous.continuousOn) fA fD fI hχ
  refine ⟨K, hK, L₀, hL₀, L₁, hL₁, i ▸ hAK, hD₀, hD₁, hP, ?_, hN⟩
  rw [← union_eq_self_of_subset_left hBe, ← sdiff_sdiff, ← sdiff_sdiff, hKL]

/-- **A sphere in a window** is a component, and the other components are those of the rest. -/
theorem pieces_of_sphere (hF : IsClosed F) (he : IsOpenEmbedding e) (h : e ⁻¹' F = sphere) :
    pieces F = insert (e '' sphere) (pieces (F \ range e)) ∧
      e '' sphere ∉ pieces (F \ range e) := by
  have i : F ∩ range e = e '' sphere := by rw [← h, image_preimage_eq_inter_range]
  have hd : Disjoint (e '' sphere) (F \ range e) := disjoint_left.2 fun x hx hx' =>
    hx'.2 (image_subset_range e _ hx)
  have hn : IsConnected (e '' sphere) := isConnected_sphere.image e he.continuous.continuousOn
  refine ⟨?_, fun hs => ?_⟩
  · conv_lhs => rw [← inter_union_sdiff F (range e), i]
    exact pieces_union_of_mem (isCompact_sphere.image he.continuous).isClosed
      (hF.sdiff he.isOpen_range) hd hn
  · obtain ⟨x, hx⟩ := hn.nonempty
    exact hd.le_bot ⟨hx, subset_of_mem_pieces hs hx⟩

end ComparisonTheorems.WehrliEmbedded
