/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.PL.BordismFilling
import Canon.DefectTQFT.Proofs.PL.StarTriangulation
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Invariance

/-!
# Invariant quantities and starrings inside

Starring a triangulation of class `C¹` at a simplex off the boundary is an exchange of named
triangulations; the completion is joined by a chain, so invariant quantities are kept.

## Main results

* `DefectTQFT.isExchangeOf_starTriangulation`: starring as an exchange.
* `DefectTQFT.IsChangeInvariant.exists_eq_starTriangulation`: starring keeps invariant quantities.
-/

open scoped Manifold ContDiff
open Finset Function AbstractSimplicialComplex
open DefectTQFT.Away
open Canon.Stellar (baseFaces push)
open StateSum (IsFlatOn)

noncomputable section

namespace DefectTQFT

section

variable {W : Type*} [TopologicalSpace W] {T : TriangulationB W} {f : Finset (Fin T.numVertices)}

open Classical in
/-- The faces of the starred triangulation by the numbers of their vertices. -/
theorem rename_baseFaces_starTriangulation (hf : f ∈ T.complex.faces) (h2 : 1 < f.card) :
    Pachner.rename Fin.valEmbedding (baseFaces (starTriangulation T f hf h2).complex) =
      Pachner.exchange (Pachner.rename Fin.valEmbedding (baseFaces T.complex))
        (f.image Fin.val) {T.numVertices} := by
  show Pachner.rename (Fin.val : Fin (T.numVertices + 1) → ℕ)
    (baseFaces (starComplex T.complex f hf h2)) = _
  rw [baseFaces_starComplex, Pachner.rename_exchange (U := Set.univ) Fin.val_injective.injOn
    (fun _ _ => Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _), Pachner.rename_rename,
    image_image, image_singleton]
  rfl

open Classical in
/-- Starring is an exchange of named triangulations. -/
theorem isExchangeOf_starTriangulation (hf : f ∈ T.complex.faces) (h2 : 1 < f.card) :
    (⟨T, Fin.valEmbedding⟩ : NamedTriangulation W ℕ).IsExchangeOf
      ⟨starTriangulation T f hf h2, Fin.valEmbedding⟩ (f.image Fin.val) {T.numVertices} := by
  set p : NamedTriangulation W ℕ := ⟨T, Fin.valEmbedding⟩
  have hne : f.Nonempty := card_pos.1 (by omega)
  have hnot : ∀ t ∈ p.faces, T.numVertices ∉ t := by
    rintro _ ⟨s, -, rfl⟩ h
    obtain ⟨i, -, hi⟩ := mem_image.1 h
    exact (ne_of_lt i.isLt) hi
  have hfne : (f.image (Fin.val : Fin T.numVertices → ℕ)).Nonempty := hne.image _
  refine ⟨Pachner.isExchange_singleton hfne
    (show f.image Fin.val ∈ p.faces from ⟨f, Or.inr hf, rfl⟩) hnot,
    rename_baseFaces_starTriangulation hf h2, fun w => ?_, fun i j i' j' ei ej hij => ?_,
    fun i i' j' ei hj => ?_⟩
  · refine ⟨(starHomeomorph T.complex f hf h2).symm w, ?_,
      congrArg T.toHomeomorph ((starHomeomorph T.complex f hf h2).apply_symm_apply w)⟩
    have hμ : (f.image Fin.val).inf' hfne (p.coord w) =
        f.inf' hne (fun i => (w : Fin T.numVertices → ℝ) i) := by
      rw [inf'_image]
      exact inf'_congr hne rfl fun i _ => p.coord_name w i
    funext v
    rw [transfer, hμ]
    by_cases hv : v < T.numVertices
    · obtain ⟨i, rfl⟩ : ∃ i : Fin T.numVertices, (i : ℕ) = v := ⟨⟨v, hv⟩, rfl⟩
      refine (NamedTriangulation.coord_name
        (⟨starTriangulation T f hf h2, Fin.valEmbedding⟩ : NamedTriangulation W ℕ)
          _ i.castSucc).trans
        ?_
      show stellarInv f hne _ i.castSucc = _
      rw [show p.coord w (i : ℕ) = (w : Fin T.numVertices → ℝ) i from p.coord_name w i,
        if_neg (by simp [hv.ne]), stellarInv, Fin.snoc_castSucc]
      simp only [mem_image, Fin.val_inj, exists_eq_right]
      split_ifs <;> ring
    · by_cases hvN : v = T.numVertices
      · subst hvN
        refine (NamedTriangulation.coord_name
          (⟨starTriangulation T f hf h2, Fin.valEmbedding⟩ : NamedTriangulation W ℕ) _
          (Fin.last _)).trans ?_
        show stellarInv f hne _ (Fin.last _) = _
        have h0 : p.coord w T.numVertices = 0 :=
          Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => (ne_of_lt i.isLt) hi
        rw [h0, if_pos (mem_singleton_self _), if_neg fun h => by
          obtain ⟨i, -, hi⟩ := mem_image.1 h
          exact (ne_of_lt i.isLt) hi, stellarInv, Fin.snoc_last,
          card_image_of_injective _ Fin.val_injective]
        simp [mul_comm]
      · have h₀ : p.coord w v = 0 := Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => by
          have hi' : (i : ℕ) = v := hi
          have hiN : (i : ℕ) < T.numVertices := i.isLt
          omega
        have h₁ : NamedTriangulation.coord
            (⟨starTriangulation T f hf h2, Fin.valEmbedding⟩ : NamedTriangulation W ℕ)
            ((starHomeomorph T.complex f hf h2).symm w) v = 0 :=
          Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => by
            have hi' : ((i : Fin (T.numVertices + 1)) : ℕ) = v := hi
            have hiN : ((i : Fin (T.numVertices + 1)) : ℕ) < T.numVertices + 1 := i.isLt
            omega
        rw [h₁, h₀, if_neg (by simp [hvN]), if_neg fun h => by
            obtain ⟨i, -, hi⟩ := mem_image.1 h
            omega]
        simp
  · have hi : (i : ℕ) = i' := ei
    have hj : (j : ℕ) = j' := ej
    exact Fin.lt_def.2 (hi ▸ hj ▸ Fin.lt_def.1 hij)
  · have hi : (i : ℕ) = i' := ei
    refine Fin.lt_def.2 (hi ▸ lt_of_lt_of_le i.isLt (not_lt.1 fun hlt => hj ⟨_, hlt⟩ rfl))

end

variable {m : ℕ} {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) 1 W] {G : Type*} [Group G]
  {α : Sort*} {o : Manifold.Orientation (𝓡∂ (m + 1)) W}
  {v : ∀ T : TriangulationB W, (T.Simplex (m + 1) → ℤˣ) →
    (Fin T.numVertices → Fin T.numVertices → G) → α}

omit [CompactSpace W] in
open Classical in
/-- **Starring inside keeps invariant quantities.** -/
theorem IsChangeInvariant.exists_eq_starTriangulation (hv : IsChangeInvariant o v) (hm : 1 ≤ m)
    {T : TriangulationB W} (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    {Bd : Set (Finset (Fin T.numVertices))} (hBd : IsBoundarySet (m := m) T Bd)
    {f : Finset (Fin T.numVertices)} (hf : f ∈ T.complex.faces) (h2 : 1 < f.card) (hfB : f ∉ Bd)
    {ε : T.Simplex (m + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (h : Fin T.numVertices → Fin T.numVertices → G)
    (hflat : ∀ s ∈ T.faces, IsFlatOn h (s : Set _))
    (h₁ : Fin (T.numVertices + 1) → Fin (T.numVertices + 1) → G)
    (hflat₁ : ∀ s : Finset (Fin (T.numVertices + 1)),
      s ∈ (starTriangulation T f hf h2).faces → IsFlatOn h₁ (s : Set _))
    (hagree : ∀ a b, {a, b} ∈ T.faces →
      {a.castSucc, b.castSucc} ∈ (starTriangulation T f hf h2).faces →
        h₁ a.castSucc b.castSucc = h a b) :
    ∃ ε₁ : (starTriangulation T f hf h2).Simplex (m + 1) → ℤˣ,
      Manifold.IsFundamentalCycle o ((starTriangulation T f hf h2).signedChain ε₁) ∧
        v (starTriangulation T f hf h2) ε₁ h₁ = v T ε h := by
  set p : NamedTriangulation W ℕ := ⟨T, Fin.valEmbedding⟩
  set p₁ : NamedTriangulation W ℕ := ⟨starTriangulation T f hf h2, Fin.valEmbedding⟩
  set A : Finset ℕ := f.image Fin.val
  set B : Set (Finset ℕ) := Pachner.rename Fin.valEmbedding
    {s | s ∈ baseFaces T.complex ∧ (s = ∅ ∨ s ∈ Bd)}
  have hex : p.IsExchangeOf p₁ A {T.numVertices} := isExchangeOf_starTriangulation hf h2
  have hfill := hBd.isFilling hT (Fin.valEmbedding : Fin T.numVertices ↪ ℕ)
  have hBK : B ⊆ p.faces := hfill.bound_subset
  have hB : Pachner.IsFiniteComplex B := hfill.isFiniteComplex_bound
  have hK : Pachner.IsFiniteComplex p.faces := p.isFiniteComplex_faces
  set X := capped B p.faces
  have hX : Pachner.IsFiniteComplex X := isFiniteComplex_capped hK fun _ _ => hB.mem_of_subset
  have hAB : A ∉ B := by
    rintro ⟨s, ⟨-, hs⟩, e⟩
    obtain rfl : s = f := Finset.image_injective Fin.val_injective e
    exact hs.elim (fun h0 => by simp [h0] at h2) hfB
  have hbase : base X = p.faces := base_capped
  have happex : apexFaces X = B := Set.ext fun t => insert_none_mem_capped hBK
  -- signs as values relative to the boundary
  have hor : IsOrientation (m + 1) B p.faces (push p.name (signedTuples T ε)) := by
    refine isOrientation_push_signedTuples fun t ht => ?_
    obtain ⟨y, hy, hypos, -⟩ := TriangulationB.exists_barycentre t.2.1
    let b : stdSimplex ℝ (Fin (m + 1)) := ⟨fun i => y.1 (t.vertex i), fun i => hy.1.1 _, by
      rw [← Finset.sum_image (f := fun j => y.1 j) t.vertex.injective.injOn,
        show univ.image t.vertex = t.1 from image_orderEmbOfFin_univ t.1 t.2.2]
      exact (sum_subset (subset_univ _) fun j _ hj => hy.2 j hj).trans hy.1.2⟩
    refine sum_face_sign_eq_zero hε t (b := b)
      (((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ht ?_)
    have hsupp : univ.filter (fun i => y.1 i ≠ 0) = t.1 := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hi => by_contra fun hn => hi (hy.2 i hn), fun hi => (hypos i hi).ne'⟩
    have hTy : t.toSingular b = T.toHomeomorph y := congrArg T.toHomeomorph <| Subtype.ext <|
      funext fun i => by
        by_cases hi : i ∈ t.1
        · obtain ⟨k, rfl⟩ : ∃ k, t.vertex k = i := by
            have := (range_orderEmbOfFin t.1 t.2.2).symm ▸ (mem_coe.2 hi)
            exact this
          exact t.map_vertex_apply _ k
        · rw [hy.2 i hi]
          exact (map_mem_closedFace t.vertex (orderEmbOfFin_mem _ _) b).2 i hi
    exact ⟨t.1, ⟨Or.inr t.2.1, Or.inr (hsupp ▸ (hBd y).1 (hTy ▸ hb))⟩, rfl⟩
  set c₀ := coneCycle (⇑(push p.name (signedTuples T ε)))
  have hc₀ : IsTopCycle (m + 1) X c₀ := hor.isTopCycle_capped hK
  have hlinks : SphereLinks none (m + 1 + 1) X := hfill.sphereLinks_capped
  have hnone : {none} ∈ X := ⟨by simpa using hK.empty_mem, fun _ => by simpa using hB.empty_mem⟩
  have hAX : A.image some ∈ X :=
    ⟨by rw [eraseNone_image_some]; exact hex.exchange.mem, fun hn => by simp at hn⟩
  have hoA : insert none (A.image some) ∉ X := fun hm => hAB <| by
    have := hm.2 (mem_insert_self _ _)
    rwa [show eraseNone (insert none (A.image some)) = A by ext; simp] at this
  have hNX : ∀ t ∈ X, some T.numVertices ∉ t := fun t ht hN => by
    obtain ⟨s, -, hs⟩ := ht.1
    have hs' : s.image Fin.val = eraseNone t := hs
    obtain ⟨i, -, hi⟩ := mem_image.1 (hs'.symm ▸ mem_eraseNone.2 hN)
    exact (ne_of_lt i.isLt) hi
  have hexX : Pachner.IsExchange X (A.image some) {some T.numVertices} :=
    Pachner.isExchange_singleton (hex.exchange.nonempty_left.image _) hAX hNX
  obtain ⟨cM, hcM, hagM, hmovesM⟩ := (carries_exchange hX hlinks (by omega) hnone hexX hoA
    (by simp)).1 c₀ hc₀
  set M := Pachner.exchange X (A.image some) {some T.numVertices}
  have hbaseM : base M = p₁.faces := by
    have he := rename_baseFaces_starTriangulation hf h2
    show base M = Pachner.rename Fin.valEmbedding (baseFaces (starTriangulation T f hf h2).complex)
    rw [he]
    ext t
    show t.image some ∈ M ↔ _
    rw [show M = Pachner.exchange X (A.image some) (({T.numVertices} : Finset ℕ).image some) by
      rw [image_singleton], Pachner.mem_exchange, Pachner.mem_exchange,
      image_subset_image_iff (Option.some_injective ℕ)]
    refine and_congr_right fun _ => or_congr ?_ ?_
    · exact (show t ∈ base X ↔ _ by rw [hbase]; rfl)
    · rw [← image_sdiff _ _ (Option.some_injective ℕ), ← image_union]
      exact (show A ∪ t \ {T.numVertices} ∈ base X ↔ _ by rw [hbase]; rfl)
  -- degrees on the names
  obtain ⟨D, hD⟩ : ∃ D : Option ℕ → Option ℕ → G,
      ∀ a b : Fin T.numVertices, D (some (a : ℕ)) (some (b : ℕ)) = h a b := by
    refine ⟨fun a b => if e : (a.getD T.numVertices < T.numVertices) ∧
        b.getD T.numVertices < T.numVertices
        then h ⟨_, e.1⟩ ⟨_, e.2⟩ else 1,
      fun a b => dif_pos ⟨a.isLt, b.isLt⟩⟩
  obtain ⟨D₁, hD₁⟩ : ∃ D : Option ℕ → Option ℕ → G,
      ∀ a b : Fin (T.numVertices + 1), D (some (a : ℕ)) (some (b : ℕ)) = h₁ a b := by
    refine ⟨fun a b => if e : (a.getD (T.numVertices + 1) < T.numVertices + 1) ∧
        b.getD (T.numVertices + 1) < T.numVertices + 1 then
      h₁ ⟨_, e.1⟩ ⟨_, e.2⟩ else 1, fun a b => dif_pos ⟨a.isLt, b.isLt⟩⟩
  have hflatD : IsFlatOff none X D := by
    intro t ht hn a ha b hb c hc
    obtain ⟨s, hs, e⟩ := ht.1
    have e' : s.image Fin.val = eraseNone t := e
    have hmem : ∀ {x}, x ∈ t → ∃ i ∈ s, some (i : ℕ) = x := fun {x} hx => by
      obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 (show x ≠ none from fun e0 => hn (e0 ▸ hx))
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (e'.symm ▸ mem_eraseNone.2 hx)
      exact ⟨i, hi, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hmem ha
    obtain ⟨j, hj, rfl⟩ := hmem hb
    obtain ⟨k, hk, rfl⟩ := hmem hc
    simp only [hD]
    exact hflat s (hs.resolve_left (ne_empty_of_mem hi)) i hi j hj k hk
  have hflatD₁ : IsFlatOff none M D₁ := by
    intro t ht hn a ha b hb c hc
    have ht' : eraseNone t ∈ base M := by
      show _ ∈ M
      rwa [image_some_eraseNone, erase_eq_of_notMem hn]
    rw [hbaseM] at ht'
    obtain ⟨s, hs, e⟩ := ht'
    have e' : s.image Fin.val = eraseNone t := e
    have hmem : ∀ {x}, x ∈ t → ∃ i ∈ s, some (i : ℕ) = x := fun {x} hx => by
      obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 (show x ≠ none from fun e0 => hn (e0 ▸ hx))
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (e'.symm ▸ mem_eraseNone.2 hx)
      exact ⟨i, hi, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hmem ha
    obtain ⟨j, hj, rfl⟩ := hmem hb
    obtain ⟨k, hk, rfl⟩ := hmem hc
    exact (hD₁ i k).trans ((hflat₁ s (hs.resolve_left (ne_empty_of_mem hi)) i hi j hj k hk).trans
      (congrArg₂ (· * ·) (hD₁ j k).symm (hD₁ i j).symm))
  have hage : AgreeEdges none X M D D₁ := by
    intro a b ha hb habX habM
    obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 ha
    obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 hb
    have e : ({some x, some y} : Finset (Option ℕ)) = ({x, y} : Finset ℕ).image some := by
      rw [image_insert, image_singleton]
    rw [e] at habX habM
    obtain ⟨s, hs, hse⟩ := hbase ▸ (show {x, y} ∈ base X from habX)
    obtain ⟨s₁, hs₁, hse₁⟩ := hbaseM ▸ (show {x, y} ∈ base M from habM)
    have hse' : s.image Fin.val = {x, y} := hse
    have hse₁' : s₁.image Fin.val = {x, y} := hse₁
    obtain ⟨i, hi, hix⟩ := mem_image.1 (hse'.symm ▸ mem_insert_self x {y})
    obtain ⟨j, hj, hjy⟩ := mem_image.1 (hse'.symm ▸ mem_insert_of_mem (mem_singleton_self y))
    subst hix hjy
    have hsij : s = {i, j} := Finset.image_injective Fin.val_injective <| by
      rw [hse', image_insert, image_singleton]
    have hs₁ij : s₁ = {i.castSucc, j.castSucc} := Finset.image_injective Fin.val_injective <| by
      rw [hse₁']
      show ({(i : ℕ), (j : ℕ)} : Finset ℕ) =
        ({i.castSucc, j.castSucc} : Finset (Fin (T.numVertices + 1))).image Fin.val
      rw [image_insert, image_singleton]
      rfl
    rw [hD, show (i : ℕ) = (i.castSucc : Fin (T.numVertices + 1)) from rfl,
      show (j : ℕ) = (j.castSucc : Fin (T.numVertices + 1)) from rfl, hD₁]
    exact hagree i j (hsij ▸ hs.resolve_left fun e0 => by simp [e0] at hi)
      (hs₁ij ▸ hs₁.resolve_left fun e0 => (by
        rw [hs₁ij] at e0
        exact insert_ne_empty _ _ e0))
  have hch : LabelledChain none (X, c₀, D) (M, cM, D₁) :=
    (labelledChain_star (o := none) (n := m + 1) (A := A.image some)
      (a := some T.numVertices) (by omega) hX
      hlinks hnone hAX hoA hNX).2.2 c₀ cM D D₁ hc₀ hcM hagM hflatD hflatD₁ hage
  -- the values after starring are signs
  have hones : ∀ g, Injective g → univ.image g ∈ p₁.faces → (baseCycle cM g).natAbs = 1 := by
    obtain ⟨q, hq, hnamed, -, -, -⟩ := exists_namedChain hch hX (p := p) hbase.symm
    have hsigned : ∀ a : NamedState W ℕ G (m + 1),
        Relation.ReflTransGen NamedStep ((p, (X, c₀, D)) : NamedState W ℕ G (m + 1)) a →
          a.1.IsSigned o a.2.2.1 := by
      intro a ha
      induction ha with
      | refl => exact ⟨ε, hε, baseCycle_coneCycle⟩
      | tail _ hstep ih => exact hstep.isSigned ih
    obtain ⟨εq, -, hCq⟩ := hsigned _ hnamed
    intro g hg hgm
    rw [show baseCycle cM = _ from hCq]
    refine (isOrientation_push_signedTuples (B := Set.univ) (φ := q.name) (ε := εq)
      fun t ht => absurd (Set.mem_univ _) ht).natAbs_eq g hg ?_
    rw [← hbaseM, ← hq] at hgm
    exact hgm
  have hcons : ∀ g : Fin (m + 1) → ℕ,
      univ.image (Fin.cons none (some ∘ g) : Fin (m + 1 + 1) → Option ℕ) =
        insert none ((univ.image g).image some) := fun g => by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have hrel := hcM.isRelativeCycle_baseCycle (P := Set.univ) fun _ _ _ => Set.subset_univ _
  rw [hbaseM] at hrel
  have hCc₀ : baseCycle c₀ = ⇑(push p.name (signedTuples T ε)) := baseCycle_coneCycle
  have hbd : ∀ g : Fin (m + 1) → ℕ, ∑ᶠ x, baseCycle cM (Fin.cons x g) =
      ∑ᶠ x, push p.name (signedTuples T ε) (Fin.cons x g) := fun g => by
    rw [← hCc₀, finsum_baseCycle_cons hc₀, finsum_baseCycle_cons hcM, neg_inj]
    exact SignedMoves.eq_of_apex_mem hmovesM (hcons g ▸ mem_insert_self _ _)
  obtain ⟨ε₁, hε₁, hC₁⟩ := hex.agreeOff.exists_signs hex.exchange.nonempty_left hε
    hrel.mem_of_ne_zero hones hrel.alternating
    (fun g hAg hNg => by
      have hkey : ∀ {C : Finset ℕ}, C.image some ⊆ univ.image (some ∘ g) → C ⊆ univ.image g :=
        fun hC => (image_subset_image_iff (Option.some_injective ℕ)).1 (by rwa [image_image])
      exact (hagM (some ∘ g) (fun hs => hAg (hkey hs))
        fun hs => hNg (hkey (by rwa [image_singleton]))).trans (coneCycle_some g))
    hbd
    (fun g hAg => by
      rw [← hCc₀, finsum_baseCycle_cons hc₀, neg_eq_zero]
      refine not_not.1 fun hne => hAB ?_
      have hm := (hc₀.mem_of_ne_zero _ hne).2
      rw [hcons] at hm
      exact hB.mem_of_subset ((insert_none_mem_capped hBK).1 hm) hAg)
    fun g hNg => finsum_eq_zero_of_forall_eq_zero fun x => not_not.1 fun hne =>
      hex.exchange.not_subset hK (hor.mem_of_ne_zero _ hne).2 (hNg.trans fun y hy => by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hy
        exact mem_image.2 ⟨i.succ, mem_univ _, Fin.cons_succ _ _ _⟩)
  refine ⟨ε₁, hε₁, ?_⟩
  refine Eq.trans ?_ (Eq.trans (eq_of_labelledChain hv (p := p) (p' := p₁) hch hX hlinks hnone
    hbase.symm
    hbaseM.symm hc₀ hflatD (fun z => ?_) (fun z z' _ e => hex.coincide z z' e)
    (fun i j i' j' ei ej _ hij => hex.lt_of_lt i j i' j' ei ej hij) hε hCc₀ hε₁ hC₁) ?_)
  · exact congrArg (v _ ε₁) (funext fun a => funext fun b => (hD₁ a b).symm)
  · show T.toHomeomorph z ∈ _ ↔ InFaces (apexFaces X) _
    rw [happex]
    refine (hBd z).trans ⟨fun hz => ?_, ?_⟩
    · obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 z.2
      set r := univ.filter fun i => (z : Fin T.numVertices → ℝ) i ≠ 0
      have hr : r ∈ T.faces := T.down_closed s hs r
        (fun i hi => by_contra fun hn => (mem_filter.1 hi).2 (hzs.2 i hn)) (by
          rw [Finset.nonempty_iff_ne_empty]
          intro h0
          have : ∀ i, (z : Fin T.numVertices → ℝ) i = 0 := fun i => by_contra fun hi =>
            notMem_empty i (h0 ▸ mem_filter.2 ⟨mem_univ i, hi⟩)
          have h1 := hzs.1.2
          simp [this] at h1)
      refine ⟨r.image Fin.val, ⟨r, ⟨Or.inr hr, Or.inr hz⟩, rfl⟩, fun x => ?_, fun x hx => ?_, ?_⟩
      · by_cases hx : ∃ i : Fin T.numVertices, (i : ℕ) = x
        · obtain ⟨i, rfl⟩ := hx
          exact (p.coord_name z i).symm ▸ hzs.1.1 i
        · exact (Function.extend_apply' (f := p.name) (z : Fin T.numVertices → ℝ) 0 x hx).ge
      · by_cases hx' : ∃ i : Fin T.numVertices, (i : ℕ) = x
        · obtain ⟨i, rfl⟩ := hx'
          refine (p.coord_name z i).trans (by_contra fun hi => hx ?_)
          exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ i, hi⟩)
        · exact Function.extend_apply' _ _ _ hx'
      · rw [sum_image Fin.val_injective.injOn]
        refine Eq.trans (sum_congr rfl fun i _ => p.coord_name z i) ?_
        exact (sum_filter_ne_zero univ).trans hzs.1.2
    · rintro ⟨_, ⟨r, ⟨hr, hrB⟩, rfl⟩, h0, hsupp, hsum⟩
      have hsub : (univ.filter fun i => (z : Fin T.numVertices → ℝ) i ≠ 0) ⊆ r := fun i hi => by
        by_contra hn
        exact (mem_filter.1 hi).2 ((p.coord_name z i).symm.trans
          (hsupp _ fun hm => hn (Fin.val_injective.mem_finset_image.1 hm)))
      have hne : (univ.filter fun i => (z : Fin T.numVertices → ℝ) i ≠ 0).Nonempty := by
        obtain ⟨s, -, hzs⟩ := Set.mem_iUnion₂.1 z.2
        obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (hzs.1.2.trans_ne one_ne_zero)
        exact ⟨i, mem_filter.2 ⟨mem_univ i, hi⟩⟩
      have hr0 : r ≠ ∅ := fun e => hne.ne_empty (subset_empty.1 (e ▸ hsub))
      exact hBd.mem_of_subset (hr.resolve_left hr0) (hrB.resolve_left hr0) hsub hne
  · exact congrArg (v T ε) (funext fun a => funext fun b => hD a b)

end DefectTQFT

end
