/-
Oriented complexes presented by complexes with cycles, and their oriented bistellar steps.
-/
import Canon.Bridge.Proofs.CraneYetter.Moves.SignChain
import Canon.Bridge.Proofs.Stellar.TopChain
import Canon.DouglasReutter.SingularManifold
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Linearize
import Canon.Lemmas.SimplicialComplex.Pachner.Faces

/-!
# Oriented bistellar steps read on complexes with cycles

An oriented complex on `Fin n` is presented by a complex on any type of vertices and a chain of
its 4-simplices when an injective renaming carries the faces and the chain of the orientation
there.  Two presentations whose complexes are equal or differ by an admissible exchange, with
chains that agree where both are not zero, are one oriented bistellar step apart.  Signed moves
of 4-simplices, with isolated vertices allowed, are of this kind.

* `DouglasReutter.SingularPachner.Presents`: presentations.
* `DouglasReutter.SingularPachner.Presents.step`, `Presents.twoWayStep`: presentations one
  step apart.
* `DouglasReutter.SingularPachner.exists_presents`: coherent signs give a presentation.
* `DouglasReutter.SingularPachner.exists_presents_of_transGen`: signed moves give chains of steps.
-/

open Canon Canon.Pachner Function AbstractSimplicialComplex

namespace DouglasReutter.SingularPachner

/-- An oriented complex on an initial segment of `ℕ`. -/
abbrev OrientedComplex :=
  Σ' (n : ℕ) (K : AbstractSimplicialComplex (Fin n)), K.stdTriangulation.Orientation 4

variable {U : Type*} [DecidableEq U] {x y : OrientedComplex} {A B : Set (Finset U)}
  {c d : (Fin 5 → U) →₀ ℤ}

/-- The renaming `g` carries the faces of `x` onto `A` and the chain of its orientation to `c`. -/
def Presents (x : OrientedComplex) (A : Set (Finset U)) (c : (Fin 5 → U) →₀ ℤ) : Prop :=
  ∃ g : Fin x.1 → U, Injective g ∧ A = Finset.image g '' Stellar.baseFaces x.2.1 ∧
    c = Stellar.push g (Stellar.topChain x.2.2)

/-- An oriented complex presents its faces and its chain. -/
theorem presents_self (x : OrientedComplex) :
    Presents x (Stellar.baseFaces x.2.1) (Stellar.topChain x.2.2) := by
  refine ⟨id, injective_id, ?_, (Stellar.push_id _).symm⟩
  simp only [Finset.image_id, Set.image_id']

/-- A renaming of a presentation is a presentation. -/
theorem Presents.image {W : Type*} [DecidableEq W] (h : Presents x A c) {e : U → W}
    (he : Set.InjOn e (Stellar.verts A)) :
    Presents x (Finset.image e '' A) (Stellar.push e c) := by
  obtain ⟨g, hg, rfl, rfl⟩ := h
  have hv : ∀ i, g i ∈ Stellar.verts (Finset.image g '' Stellar.baseFaces x.2.1) := fun i =>
    ⟨_, ⟨{i}, Or.inr (x.2.1.singleton_mem i), rfl⟩, by simp⟩
  refine ⟨e ∘ g, fun i j hij => hg (he (hv i) (hv j) hij), ?_, Stellar.push_push g e _⟩
  rw [Set.image_image]
  exact Set.image_congr fun s _ => Finset.image_image

omit [DecidableEq U] in
/-- The chain of a presentation on the image of a listed 4-simplex. -/
theorem push_topChain_apply {g : Fin x.1 → U} (hg : Injective g)
    (s : x.2.1.stdTriangulation.Simplex 4) (π : Equiv.Perm (Fin 5)) :
    Stellar.push g (Stellar.topChain x.2.2) (g ∘ (s.vertex ∘ π)) =
      (Equiv.Perm.sign π : ℤ) * (x.2.2.sign s : ℤ) :=
  (Finsupp.mapDomain_apply hg.comp_left _ _).trans (Stellar.topChain_vertex_comp x.2.2 s π)

/-- **Presentations one step apart.** -/
theorem Presents.step [Countable U] (hx : Presents x A c) (hy : Presents y B d)
    (hmove : B = A ∨ ∃ P Q, _root_.Pachner.IsExchange A P Q ∧
      _root_.Pachner.IsAdmissible (some 5) A P Q ∧ B = _root_.Pachner.exchange A P Q)
    (hagree : ∀ τ, c τ ≠ 0 → d τ ≠ 0 → c τ = d τ) : IsOrientedBistellarStep x y := by
  classical
  obtain ⟨j, hj⟩ := exists_injective_nat U
  obtain ⟨g, hg, rfl, rfl⟩ := hx
  obtain ⟨g', hg', rfl, rfl⟩ := hy
  refine ⟨⟨j ∘ g, hj.comp hg⟩, ⟨j ∘ g', hj.comp hg'⟩, ?_, ?_⟩
  · have haug : ∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (h : Fin n → U)
        (hh : Injective (j ∘ h)),
        _root_.Pachner.augment (K.toPreAbstractSimplicialComplex.map (⟨j ∘ h, hh⟩ : _ ↪ ℕ)) =
          _root_.Pachner.rename j (Finset.image h '' Stellar.baseFaces K) := fun K h hh => by
      rw [_root_.Pachner.augment_map]
      exact (_root_.Pachner.rename_rename h j _).symm
    set P₀ := x.2.1.toPreAbstractSimplicialComplex.map (⟨j ∘ g, hj.comp hg⟩ : _ ↪ ℕ)
    rcases hmove with h | ⟨P, Q, hex, hadm, h⟩
    · exact Or.inl (_root_.Pachner.augment_injective
        ((haug _ g (hj.comp hg)).trans (h ▸ (haug _ g' (hj.comp hg')).symm)))
    refine Or.inr ?_
    have hfin : _root_.Pachner.IsFiniteComplex (_root_.Pachner.augment P₀) :=
      _root_.Pachner.isFiniteComplex_augment ((Set.toFinite _).image _)
    have hinj : Set.InjOn j Set.univ := hj.injOn
    have hU : ∀ t ∈ Finset.image g '' Stellar.baseFaces x.2.1, (t : Set U) ⊆ Set.univ :=
      fun _ _ => Set.subset_univ _
    have hex' := hex.rename hinj hU (Set.subset_univ _)
    rw [← haug _ g (hj.comp hg)] at hex'
    have hadm' : _root_.Pachner.IsAdmissible (some 5) (_root_.Pachner.augment P₀)
        (P.image j) (Q.image j) := by
      intro d hd
      refine ⟨?_, fun w hPw hQw hm => ?_⟩
      · rw [Finset.card_image_of_injective _ hj, Finset.card_image_of_injective _ hj]
        exact (hadm d hd).1
      · rw [haug _ g (hj.comp hg)] at hm
        obtain ⟨t, ht, he⟩ := hm
        obtain ⟨w', hw', rfl⟩ : ∃ w' ⊆ t, w'.image j = w := by
          refine Finset.subset_image_iff.1 ?_
          rw [show t.image j = P.image j ∪ w from he]
          exact Finset.subset_union_right
        rw [Finset.disjoint_image hj] at hPw hQw
        rw [← Finset.image_union] at he
        rw [Finset.image_injective hj he] at ht
        rw [(hadm d hd).2 w' hPw hQw ht, Finset.image_empty]
    obtain ⟨L, hL, hLe⟩ := _root_.Pachner.exists_isBistellarMoveOfDim hfin hex' hadm'
    suffices e : L = y.2.1.toPreAbstractSimplicialComplex.map (⟨j ∘ g', hj.comp hg'⟩ : _ ↪ ℕ) from
      e ▸ hL
    refine _root_.Pachner.augment_injective (hLe.trans ?_)
    rw [haug _ g' (hj.comp hg'), h, _root_.Pachner.rename_exchange hinj hU (Set.subset_univ _)
      (Set.subset_univ _), haug _ g (hj.comp hg)]
  · intro s t π h
    have e : g' ∘ (t.vertex ∘ (1 : Equiv.Perm (Fin 5))) = g ∘ (s.vertex ∘ π) :=
      funext fun i => hj (h i)
    have h1 := push_topChain_apply hg s π
    have h2 := push_topChain_apply hg' t 1
    rw [e, Equiv.Perm.sign_one, Units.val_one, one_mul] at h2
    have key := hagree _ (by rw [h1, ← Units.val_mul]; exact Units.ne_zero _)
      (by rw [h2]; exact Units.ne_zero _)
    rw [h1, h2] at key
    exact Units.ext (by rw [Units.val_mul, key])

/-- The faces of a presentation form a finite complex. -/
theorem Presents.isFiniteComplex (h : Presents x A c) : _root_.Pachner.IsFiniteComplex A := by
  obtain ⟨g, -, rfl, -⟩ := h
  refine ⟨⟨∅, Or.inl rfl, Finset.image_empty g⟩, ?_, Finset.univ.image g, ?_⟩
  · rintro _ t ⟨s, hs, rfl⟩ ht
    obtain ⟨r, hr, rfl⟩ := Finset.subset_image_iff.1 ht
    refine ⟨r, ?_, rfl⟩
    rcases hs with rfl | hs
    · exact Or.inl (Finset.subset_empty.1 hr)
    · exact r.eq_empty_or_nonempty.imp_right ((x.2.1.isRelLowerSet_faces hs).2 hr)
  · rintro _ ⟨s, -, rfl⟩
    exact Finset.image_subset_image (Finset.subset_univ s)

/-- Oriented complexes one bistellar step apart, in either order. -/
abbrev TwoWayStep (x y : OrientedComplex) : Prop :=
  IsOrientedBistellarStep x y ∧ IsOrientedBistellarStep y x

/-- Presentations one step apart are one step apart in either order. -/
theorem Presents.twoWayStep [Countable U] (hx : Presents x A c) (hy : Presents y B d)
    (hmove : B = A ∨ ∃ P Q, _root_.Pachner.IsExchange A P Q ∧
      _root_.Pachner.IsAdmissible (some 5) A P Q ∧ B = _root_.Pachner.exchange A P Q)
    (hagree : ∀ τ, c τ ≠ 0 → d τ ≠ 0 → c τ = d τ) : TwoWayStep x y := by
  refine ⟨hx.step hy hmove hagree,
    hy.step hx ?_ fun τ h1 h2 => (hagree τ h2 h1).symm⟩
  obtain rfl | ⟨P, Q, hex, hadm, rfl⟩ := hmove
  · exact Or.inl rfl
  have hfin := hx.isFiniteComplex
  refine Or.inr ⟨Q, P, hex.symm hfin, fun e he => ⟨?_, fun w hQw hPw hm => ?_⟩,
    (hex.exchange_exchange hfin).symm⟩
  · rw [add_comm]
    exact (hadm e he).1
  · exact (hadm e he).2 w hPw hQw
      ((hex.union_mem_exchange_iff_of_disjoint hfin hPw hQw).1 hm)

/-- The faces of the 4-simplices `F` and the points `S`. -/
def withPoints (F : Finset (Finset U)) (S : Finset U) : Set (Finset U) :=
  complexOf F ∪ (fun z => {z}) '' (S : Set U)

omit [DecidableEq U] in
/-- A set with two or more members is a face only of the 4-simplices. -/
theorem mem_withPoints_iff_of_two_le {F : Finset (Finset U)} {S : Finset U} {t : Finset U}
    (ht : 2 ≤ t.card) : t ∈ withPoints F S ↔ ∃ f ∈ F, t ⊆ f := by
  constructor
  · rintro ((rfl | h) | ⟨z, -, rfl⟩)
    · simp at ht
    · exact h
    · simp at ht
  · exact fun h => Or.inl (Or.inr h)

/-- The chain of a presentation of good faces is a cycle on them with unit values. -/
theorem Presents.isCycle {F : Finset (Finset U)} {S : Finset U}
    (h : Presents x (withPoints F S) c) :
    Stellar.IsCycle (complexOf F) c ∧
      ∀ f ∈ F, f.card = 5 → ∃ t, Finset.univ.image t = f ∧ IsUnit (c t) := by
  obtain ⟨g, hg, hA, rfl⟩ := h
  have hc := Stellar.isCycle_topChain (T := x.2.1.stdTriangulation) (n := 4) (by norm_num) x.2.2
  refine ⟨?_, fun f hf hf5 => ?_⟩
  · have hc' := hc.push g (K := withPoints F S) fun s hs => hA ▸ Set.mem_image_of_mem _ hs
    refine hc'.mono fun s hs => ?_
    refine Or.inr ((mem_withPoints_iff_of_two_le ?_).1 (hc'.image_mem s hs))
    rw [Finset.card_image_of_injective _ (hc'.injective_of_mem_support hs)]
    simp
  · obtain ⟨s, hs, rfl⟩ : f ∈ Finset.image g '' Stellar.baseFaces x.2.1 :=
      hA ▸ Or.inl (Or.inr ⟨f, hf, subset_rfl⟩)
    rw [Finset.card_image_of_injective _ hg] at hf5
    let t : x.2.1.stdTriangulation.Simplex 4 :=
      ⟨s, hs.resolve_left (Finset.card_pos.1 (by omega)).ne_empty, hf5⟩
    refine ⟨g ∘ (t.vertex ∘ (1 : Equiv.Perm (Fin 5))), ?_, ?_⟩
    · rw [← Finset.image_image, Stellar.image_vertex_comp]
    · rw [push_topChain_apply hg, ← Units.val_mul]
      exact Units.isUnit _

section Signs

variable {U : Type*} [LinearOrder U] {x : OrientedComplex} {c : (Fin 5 → U) →₀ ℤ}
  {F : Finset (Finset U)} {σ : Finset U → ℤˣ} {S : Finset U}

/-- Chains of the same signs are equal. -/
theorem isSignChain_unique {c' : (Fin 5 → U) →₀ ℤ} (h : IsSignChain F σ c)
    (h' : IsSignChain F σ c') : c = c' := by
  refine Finsupp.ext fun t => ?_
  by_cases ht : Injective t ∧ Finset.univ.image t ∈ F
  · rw [(h t).1 ht, (h' t).1 ht]
  · rw [(h t).2 ht, (h' t).2 ht]

/-- Of an increasing listing, the `i`-th entry has `i` vertices before it. -/
theorem position_image_eq {t : Fin 5 → U} (ht : StrictMono t) (i : Fin 5) :
    position (Finset.univ.image t) (t i) = i := by
  rw [position, Finset.filter_image, Finset.card_image_of_injective _ ht.injective]
  simp [ht.lt_iff_lt, Finset.filter_gt_eq_Iio]

/-- **Coherent signs give a presentation**, with any finite set of further points. -/
theorem exists_presents (hF : IsPseudoFacets F) (hσ : IsCoherent F σ) (S : Finset U) :
    ∃ x c, Presents x (withPoints F S) c ∧ IsSignChain F σ c := by
  classical
  set W := F.biUnion id ∪ S
  set g : Fin W.card ↪o U := W.orderEmbOfFin rfl
  have hAW : ∀ t ∈ withPoints F S, ∃ u : Finset (Fin W.card), u.image g = t := by
    intro t ht
    have hsub : t ⊆ W := by
      rcases ht with (rfl | ⟨f, hf, htf⟩) | ⟨z, hz, rfl⟩
      · exact Finset.empty_subset _
      · exact htf.trans ((Finset.subset_biUnion_of_mem id hf).trans Finset.subset_union_left)
      · exact Finset.singleton_subset_iff.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hz))
    rw [← Finset.image_orderEmbOfFin_univ W rfl] at hsub
    obtain ⟨u, -, hu⟩ := Finset.subset_image_iff.1 hsub
    exact ⟨u, hu⟩
  have hlow : ∀ {s t : Finset U}, s ∈ withPoints F S → t ⊆ s → t ∈ withPoints F S := by
    intro s t hs hts
    rcases hs with (rfl | ⟨f, hf, hsf⟩) | ⟨z, hz, rfl⟩
    · exact Or.inl (Or.inl (Finset.subset_empty.1 hts))
    · exact Or.inl (Or.inr ⟨f, hf, hts.trans hsf⟩)
    · exact (Finset.subset_singleton_iff.1 hts).elim (fun h => Or.inl (Or.inl h))
        fun h => Or.inr ⟨z, hz, h.symm⟩
  let K : AbstractSimplicialComplex (Fin W.card) :=
    { faces := {u | u.Nonempty ∧ u.image g ∈ withPoints F S}
      isRelLowerSet_faces := fun _ hs =>
        ⟨hs.1, fun _ hts ht => ⟨ht, hlow hs.2 (Finset.image_subset_image hts)⟩⟩
      singleton_mem := fun i => ⟨Finset.singleton_nonempty i, by
        rw [Finset.image_singleton]
        rcases Finset.mem_union.1 (Finset.orderEmbOfFin_mem W rfl i) with h | h
        · obtain ⟨f, hf, hif⟩ := Finset.mem_biUnion.1 h
          exact Or.inl (Or.inr ⟨f, hf, Finset.singleton_subset_iff.2 hif⟩)
        · exact Or.inr ⟨_, h, rfl⟩⟩ }
  have himg : ∀ s : K.stdTriangulation.Simplex 4, s.1.image g ∈ F := fun s => by
    have hc : (s.1.image g).card = 5 := by
      rw [Finset.card_image_of_injective _ g.injective, s.2.2]
    obtain ⟨f, hf, hsf⟩ := (mem_withPoints_iff_of_two_le (by omega)).1 s.2.1.2
    rwa [Finset.eq_of_subset_of_card_le hsf (by rw [hc, hF.card_eq f hf])]
  let o : K.stdTriangulation.Orientation 4 :=
    { sign := fun s => σ (s.1.image g)
      boundary_eq_zero := fun t ht => by
        -- the contribution of a 4-simplex to a tetrahedron
        have hterm : ∀ (s : K.stdTriangulation.Simplex 4) (a : U), t.card = 4 →
            a ∉ t.image g → s.1.image g = insert a (t.image g) →
            (∑ i : Fin 5, if s.1.erase (s.vertex i) = t then
              (-1) ^ (i : ℕ) * (σ (s.1.image g) : ℤ) else 0) =
              (faceSign σ (insert a (t.image g)) a : ℤ) := by
          intro s a hc ha hs
          obtain ⟨v, hv, hva⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_insert_self a _)
          obtain ⟨i₀, rfl⟩ : ∃ i, s.vertex i = v := by
            rw [← Finset.image_orderEmbOfFin_univ s.1 s.2.2] at hv
            obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hv
            exact ⟨i, hi⟩
          have hiff : ∀ i, s.1.erase (s.vertex i) = t ↔ i = i₀ := fun i => by
            constructor
            · intro he
              by_contra hne
              refine ha (he ▸ hva ▸ Finset.mem_image_of_mem g (Finset.mem_erase.2
                ⟨fun e => hne (s.vertex.injective e).symm, hv⟩))
            · rintro rfl
              refine Finset.image_injective g.injective ?_
              rw [Finset.image_erase g.injective, hs, hva, Finset.erase_insert ha]
          simp_rw [hiff]
          rw [Finset.sum_ite_eq' Finset.univ i₀, if_pos (Finset.mem_univ _), faceSign, ← hs,
            ← hva]
          have hpos : position (s.1.image g) (g (s.vertex i₀)) = i₀ := by
            have := position_image_eq (t := g ∘ s.vertex)
              (g.strictMono.comp s.vertex.strictMono) i₀
            rwa [← Finset.image_image,
              show Finset.univ.image s.vertex = s.1 from Finset.image_orderEmbOfFin_univ _ _]
              at this
          rw [hpos, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
            mul_comm]
        have hzero : ∀ (s : K.stdTriangulation.Simplex 4), ¬t ⊆ s.1 ∨ t.card ≠ 4 →
            (∑ i : Fin 5, if s.1.erase (s.vertex i) = t then
              (-1) ^ (i : ℕ) * (σ (s.1.image g) : ℤ) else 0) = 0 := fun s h =>
          Finset.sum_eq_zero fun i _ => if_neg fun he => h.elim
            (fun hn => hn (by rw [← he]; exact Finset.erase_subset _ _))
            (fun hn => hn (by
              rw [← he, Finset.card_erase_of_mem (show s.vertex i ∈ s.1 from
                Finset.orderEmbOfFin_mem _ _ _), s.2.2]))
        rw [finsum_eq_sum_of_fintype]
        by_cases hc : t.card = 4
        swap
        · exact Finset.sum_eq_zero fun s _ => hzero s (Or.inr hc)
        have hτc : (t.image g).card = 4 := by rw [Finset.card_image_of_injective _ g.injective, hc]
        obtain ⟨f, hf, htf⟩ := (mem_withPoints_iff_of_two_le (by omega)).1 ht.2
        obtain ⟨p, q, hpq, hpair⟩ :=
          Finset.card_eq_two.1 (hF.tetrahedron _ hτc f hf htf)
        have hcof : ∀ r, r = p ∨ r = q → ∃ (a : U) (s : K.stdTriangulation.Simplex 4),
            a ∉ t.image g ∧ r = insert a (t.image g) ∧ s.1.image g = r := by
          intro r hr
          obtain ⟨hrF, htr⟩ := Finset.mem_filter.1 (hpair ▸ (by simpa using hr) :
            r ∈ F.filter fun h => t.image g ⊆ h)
          obtain ⟨a, har, hat⟩ := Finset.not_subset.1 fun h : r ⊆ t.image g => by
            have := Finset.card_le_card h
            rw [hF.card_eq r hrF] at this
            omega
          obtain ⟨u, hu⟩ := hAW r (Or.inl (Or.inr ⟨r, hrF, subset_rfl⟩))
          have huc : u.card = 5 := by
            rw [← Finset.card_image_of_injective _ g.injective, hu, hF.card_eq r hrF]
          refine ⟨a, ⟨u, ⟨Finset.card_pos.1 (by omega), ?_⟩, huc⟩, hat,
            (Finset.eq_of_subset_of_card_le (Finset.insert_subset har htr) ?_).symm, hu⟩
          · rw [hu]
            exact Or.inl (Or.inr ⟨r, hrF, subset_rfl⟩)
          · rw [Finset.card_insert_of_notMem hat, hτc, hF.card_eq r hrF]
        obtain ⟨a, sa, ha, hpa, hsa⟩ := hcof p (Or.inl rfl)
        obtain ⟨b, sb, hb, hqb, hsb⟩ := hcof q (Or.inr rfl)
        have hne : sa ≠ sb := fun e => hpq (hsa.symm.trans (e ▸ hsb))
        have hab : a ≠ b := fun e => hpq (hpa.trans (e ▸ hqb.symm))
        rw [Finset.sum_eq_add sa sb hne (fun s _ hs => hzero s (Or.inl fun hts => ?_))
          (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
        · rw [hterm sa a hc ha (hsa.trans hpa), hterm sb b hc hb (hsb.trans hqb)]
          have hmemF : ∀ r, r = p ∨ r = q → r ∈ F := fun r hr => by
            have : r ∈ ({p, q} : Finset (Finset U)) := by simpa using hr
            rw [← hpair] at this
            exact (Finset.mem_filter.1 this).1
          have hcoh := hσ (t.image g) a b ha hb hab
            (hpa ▸ hmemF p (Or.inl rfl)) (hqb ▸ hmemF q (Or.inr rfl))
          rw [hcoh, Units.val_neg, neg_add_cancel]
        · have hmem : s.1.image g ∈ F.filter fun h => t.image g ⊆ h :=
            Finset.mem_filter.2 ⟨himg s, Finset.image_subset_image hts⟩
          rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact hs.1 (Subtype.ext (Finset.image_injective g.injective (h.trans hsa.symm)))
          · exact hs.2 (Subtype.ext (Finset.image_injective g.injective (h.trans hsb.symm))) }
  refine ⟨⟨W.card, K, o⟩, Stellar.push g (Stellar.topChain o),
    ⟨g, g.injective, ?_, rfl⟩, fun τ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · show withPoints F S = Finset.image g '' Stellar.baseFaces K
    refine Set.ext fun t => ⟨fun ht => ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hAW t ht
      refine ⟨u, ?_, hu⟩
      rcases u.eq_empty_or_nonempty with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, hu.symm ▸ ht⟩
    · rintro ⟨u, rfl | hu, rfl⟩
      · exact Or.inl (Or.inl (Finset.image_empty g))
      · exact hu.2
  · obtain ⟨hinj, hτF⟩ := h
    obtain ⟨u, hu⟩ := hAW _ (Or.inl (Or.inr ⟨_, hτF, subset_rfl⟩))
    have hval : ∀ i, ∃ v, g v = τ i := fun i => by
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1
        (hu.symm ▸ Finset.mem_image_of_mem τ (Finset.mem_univ i) : τ i ∈ u.image g)
      exact ⟨v, hv⟩
    choose τ' hτ' using hval
    have hτeq : g ∘ τ' = τ := funext hτ'
    have hinj' : Injective τ' := (hτeq ▸ hinj).of_comp
    have hface : Finset.univ.image τ' ∈ K.stdTriangulation.complex.faces :=
      ⟨Finset.univ_nonempty.image _, by
        rw [Finset.image_image, hτeq]
        exact Or.inl (Or.inr ⟨_, hτF, subset_rfl⟩)⟩
    obtain ⟨s, π, rfl⟩ := Stellar.exists_vertex_comp_eq hinj' hface
    subst hτeq
    rw [push_topChain_apply (x := ⟨W.card, K, o⟩) g.injective, ← Units.val_mul,
      ← comp_assoc, tupleSign_comp (g.injective.comp s.vertex.injective),
      show tupleSign (g ∘ s.vertex) = 1 from Finset.prod_eq_one fun _ _ => Finset.prod_eq_one
        fun _ hj => if_pos (g.strictMono (s.vertex.strictMono (Finset.mem_Ioi.1 hj))), mul_one]
    congr 2
    show σ (s.1.image g) = _
    rw [comp_assoc, ← Finset.image_image, Stellar.image_vertex_comp]
  · by_contra hne
    obtain ⟨τ', hτ', rfl⟩ :=
      Stellar.exists_of_mem_support_push (Finsupp.mem_support_iff.2 hne)
    have hc := Stellar.isCycle_topChain (by norm_num) o
    have hi := hc.injective_of_mem_support hτ'
    refine h ⟨g.injective.comp hi, ?_⟩
    obtain ⟨s, π, rfl⟩ := Stellar.exists_vertex_comp_eq hi ((hc.image_mem τ' hτ').resolve_left
      (Finset.univ_nonempty.image _).ne_empty)
    rw [← Finset.image_image, Stellar.image_vertex_comp]
    exact himg s

/-- The vertices stay along a move at a set with two or more vertices. -/
theorem exists_mem_flip {A B : Finset U} (hA : 2 ≤ A.card) {z : U} {f : Finset U} (hf : f ∈ F)
    (hz : z ∈ f) : ∃ f' ∈ Bistellar.flip F A B, z ∈ f' := by
  classical
  by_cases ho : f ∈ Bistellar.omitting A B
  · obtain ⟨b, -, rfl⟩ := Bistellar.mem_omitting.1 ho
    obtain ⟨a, ha, haz⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) z
    refine ⟨(B ∪ A).erase a, Bistellar.mem_flip.2 (Or.inr (Bistellar.mem_omitting.2 ⟨a, ha, rfl⟩)),
      Finset.mem_erase.2 ⟨haz.symm, ?_⟩⟩
    rw [Finset.union_comm]
    exact Finset.mem_of_mem_erase hz
  · exact ⟨f, Bistellar.mem_flip.2 (Or.inl ⟨hf, ho⟩), hz⟩

/-- A move of 4-simplices is an admissible exchange of their faces, with points outside kept. -/
theorem exchange_withPoints {A B : Finset U} (hF : IsPseudoFacets F) (h : CanMove F A B)
    (hA : 2 ≤ A.card) (hS : ∀ z ∈ S, ∀ f ∈ Bistellar.flip F A B, z ∉ f) :
    _root_.Pachner.IsExchange (withPoints F S) A B ∧
      _root_.Pachner.IsAdmissible (some 5) (withPoints F S) A B ∧
      withPoints (Bistellar.flip F A B) S =
        _root_.Pachner.exchange (withPoints F S) A B := by
  classical
  obtain ⟨b₀, hb₀⟩ := h.nonempty
  have hd := h.disjoint
  have hAw : ∀ w, A ∪ w ∈ withPoints F S → A ∪ w ⊆ A ∪ B := by
    intro w hw
    obtain ⟨f, hf, hsf⟩ := (mem_withPoints_iff_of_two_le
      (hA.trans (Finset.card_le_card Finset.subset_union_left))).1 hw
    obtain ⟨b, -, rfl⟩ := Bistellar.mem_omitting.1
      (hF.mem_omitting_of_subset h hA hf (Finset.subset_union_left.trans hsf))
    exact hsf.trans (Finset.erase_subset _ _)
  have hsub : ∀ {t}, t ⊆ A ∪ B → ¬B ⊆ t → ∃ f ∈ F, t ⊆ f := fun ht hB => by
    obtain ⟨b, hb, hbt⟩ := Finset.not_subset.1 hB
    exact ⟨_, h.mem b hb, fun z hz => Finset.mem_erase.2 ⟨fun e => hbt (e ▸ hz), ht hz⟩⟩
  refine ⟨⟨Finset.card_pos.1 (by omega), h.nonempty, hd, ?_, ?_, fun t ht hB hm => ?_⟩,
    fun d hd' => ⟨?_, fun w hAd hBd hm => ?_⟩, Set.ext fun t => ?_⟩
  · exact Or.inl (Or.inr (hsub Finset.subset_union_left fun hB =>
      Finset.disjoint_left.1 hd (hB hb₀) hb₀))
  · rintro ((hB | ⟨f, hf, hBf⟩) | ⟨z, hz, hzB⟩)
    · exact h.nonempty.ne_empty hB
    · exact h.not_face f hf hBf
    · obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.1 (by omega)
      have hzB' : z ∈ B := hzB ▸ Finset.mem_singleton_self z
      refine hS z hz ((B ∪ A).erase a)
        (Bistellar.mem_flip.2 (Or.inr (Bistellar.mem_omitting.2 ⟨a, ha, rfl⟩)))
        (Finset.mem_erase.2 ⟨fun e => Finset.disjoint_left.1 hd ha (e ▸ hzB'),
          Finset.mem_union_left _ hzB'⟩)
  · refine Or.inl (Or.inr (hsub (Finset.union_subset Finset.subset_union_left fun z hz => ?_)
      fun hB' => hB fun z hz => (Finset.mem_union.1 (hB' hz)).resolve_left
        (Finset.disjoint_right.1 hd hz)))
    by_cases hzB : z ∈ B
    · exact Finset.mem_union_right _ hzB
    · exact hAw _ hm (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hz, hzB⟩))
  · obtain rfl : 5 = d := by simpa using hd'
    rw [← Finset.card_union_of_disjoint hd, h.card_eq]
  · refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
    rcases Finset.mem_union.1 (hAw w hm (Finset.mem_union_right _ hz)) with hz' | hz'
    · exact Finset.disjoint_left.1 hAd hz' hz
    · exact Finset.disjoint_left.1 hBd hz' hz
  · rw [_root_.Pachner.mem_exchange]
    constructor
    · rintro ((rfl | ⟨f, hf, htf⟩) | ⟨z, hz, rfl⟩)
      · exact ⟨fun h' => absurd (Finset.card_le_card h') (by rw [Finset.card_empty]; omega),
          Or.inl (Or.inl (Or.inl rfl))⟩
      · rcases Bistellar.mem_flip.1 hf with ⟨hfF, hfo⟩ | hfN
        · exact ⟨fun hAt => hfo (hF.mem_omitting_of_subset h hA hfF (hAt.trans htf)),
            Or.inl (Or.inl (Or.inr ⟨f, hfF, htf⟩))⟩
        · obtain ⟨a, ha, rfl⟩ := Bistellar.mem_omitting.1 hfN
          refine ⟨fun hAt => Finset.notMem_erase a _ (htf (hAt ha)), Or.inr (Or.inl (Or.inr
            (hsub (Finset.union_subset Finset.subset_union_left fun z hz => ?_) fun hB => ?_)))⟩
          · rw [Finset.union_comm]
            exact Finset.mem_of_mem_erase (htf (Finset.mem_sdiff.1 hz).1)
          · rcases Finset.mem_union.1 (hB hb₀) with hb | hb
            · exact Finset.disjoint_left.1 hd hb hb₀
            · exact (Finset.mem_sdiff.1 hb).2 hb₀
      · exact ⟨fun h' => by have := Finset.card_le_card h'; simp at this; omega,
          Or.inl (Or.inr ⟨z, hz, rfl⟩)⟩
    · rintro ⟨hAt, hm⟩
      obtain ⟨a, ha, hat⟩ := Finset.not_subset.1 hAt
      have hnew : t ⊆ A ∪ B → t ∈ withPoints (Bistellar.flip F A B) S := fun ht =>
        Or.inl (Or.inr ⟨(B ∪ A).erase a,
          Bistellar.mem_flip.2 (Or.inr (Bistellar.mem_omitting.2 ⟨a, ha, rfl⟩)),
          fun z hz => Finset.mem_erase.2
            ⟨fun e => hat (e ▸ hz), Finset.union_comm A B ▸ ht hz⟩⟩)
      rcases hm with ((rfl | ⟨f, hf, htf⟩) | hz) | hm
      · exact Or.inl (Or.inl rfl)
      · by_cases ho : f ∈ Bistellar.omitting A B
        · obtain ⟨b, -, rfl⟩ := Bistellar.mem_omitting.1 ho
          exact hnew (htf.trans (Finset.erase_subset _ _))
        · exact Or.inl (Or.inr ⟨f, Bistellar.mem_flip.2 (Or.inl ⟨hf, ho⟩), htf⟩)
      · exact Or.inr hz
      · refine hnew fun z hz => ?_
        by_cases hzB : z ∈ B
        · exact Finset.mem_union_right _ hzB
        · exact hAw _ hm (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hz, hzB⟩))

/-- **Signed moves give chains of oriented steps.** -/
theorem exists_presents_of_transGen [Countable U] {p q : Finset (Finset U) × (Finset U → ℤˣ)}
    (h : Relation.TransGen SignedMove p q) (hS : ∀ z ∈ S, ∀ f ∈ q.1, z ∉ f)
    (hF : IsPseudoFacets p.1) (hσ : IsCoherent p.1 p.2) (hx : Presents x (withPoints p.1 S) c)
    (hc : IsSignChain p.1 p.2 c) :
    IsPseudoFacets q.1 ∧ IsCoherent q.1 q.2 ∧
      ∃ y d, Presents y (withPoints q.1 S) d ∧ IsSignChain q.1 q.2 d ∧
        Relation.ReflTransGen TwoWayStep x y := by
  classical
  have one : ∀ {r r' : Finset (Finset U) × (Finset U → ℤˣ)} {y : OrientedComplex}
      {d : (Fin 5 → U) →₀ ℤ}, SignedMove r r' → (∀ z ∈ S, ∀ f ∈ r'.1, z ∉ f) →
      IsPseudoFacets r.1 → IsCoherent r.1 r.2 → Presents y (withPoints r.1 S) d →
      IsSignChain r.1 r.2 d →
      IsPseudoFacets r'.1 ∧ IsCoherent r'.1 r'.2 ∧ ∃ y' d', Presents y' (withPoints r'.1 S) d' ∧
        IsSignChain r'.1 r'.2 d' ∧ TwoWayStep y y' := by
    intro r r' y d hm hS' hr hco hy hd
    obtain ⟨F₁, σ₁⟩ := r
    obtain ⟨F₂, σ₂⟩ := r'
    have hco' := hr.coherent_signedMove hco hm
    obtain ⟨A, B, hcan, hA, hF₂, hsame, -⟩ := hm
    dsimp only at hF₂ hsame hr hS' hd hy hco hco' ⊢
    subst hF₂
    obtain ⟨y', d', hy', hd'⟩ := exists_presents (hr.flip hcan) hco' S
    obtain ⟨hex, hadm, he⟩ := exchange_withPoints hr hcan hA hS'
    refine ⟨hr.flip hcan, hco', y', d', hy', hd',
      hy.twoWayStep hy' (Or.inr ⟨A, B, hex, hadm, he⟩) fun τ h1 h2 => ?_⟩
    obtain ⟨hi, hf⟩ : Injective τ ∧ Finset.univ.image τ ∈ F₁ :=
      by_contra fun hn => h1 ((hd τ).2 hn)
    have hf' : Finset.univ.image τ ∈ Bistellar.flip F₁ A B :=
      (not_not.1 fun hn => h2 ((hd' τ).2 hn)).2
    have ho : Finset.univ.image τ ∉ Bistellar.omitting A B := by
      rcases Bistellar.mem_flip.1 hf' with ⟨-, ho⟩ | hN
      · exact ho
      · exact absurd hN (Finset.disjoint_left.1 hcan.disjoint_omitting hf)
    rw [(hd τ).1 ⟨hi, hf⟩, (hd' τ).1 ⟨hi, hf'⟩, hsame _ hf ho]
  have mono : ∀ {r r' : Finset (Finset U) × (Finset U → ℤˣ)}, SignedMove r r' →
      (∀ z ∈ S, ∀ f ∈ r'.1, z ∉ f) → ∀ z ∈ S, ∀ f ∈ r.1, z ∉ f := by
    rintro r r' ⟨A, B, -, hA, hr', -⟩ h' z hz f hf hzf
    obtain ⟨f', hf', hzf'⟩ := exists_mem_flip (B := B) hA hf hzf
    exact h' z hz f' (hr' ▸ hf') hzf'
  induction h with
  | single hm =>
    obtain ⟨h1, h2, y, d, h3, h4, h5⟩ := one hm hS hF hσ hx hc
    exact ⟨h1, h2, y, d, h3, h4, .single h5⟩
  | tail _ hm ih =>
    obtain ⟨h1, h2, y, d, h3, h4, h5⟩ := ih (mono hm hS)
    obtain ⟨h1', h2', y', d', h3', h4', h5'⟩ := one hm hS h1 h2 h3 h4
    exact ⟨h1', h2', y', d', h3', h4', h5.tail h5'⟩

end Signs

end DouglasReutter.SingularPachner
