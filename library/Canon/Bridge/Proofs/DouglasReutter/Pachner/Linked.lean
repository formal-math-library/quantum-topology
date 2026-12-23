/-
Oriented bistellar steps along a chain of starrings of edges.
-/
import Canon.Bridge.Proofs.DouglasReutter.Pachner.Step
import Canon.Bridge.Proofs.CraneYetter.Moves.Good
import Canon.Bridge.Proofs.CraneYetter.Moves.Renaming
import Canon.Bridge.Proofs.Stellar.Linked

/-!
# Oriented bistellar steps along linked complexes

A good complex consists of the faces of good 4-simplices and of isolated points.  An oriented
complex reaches a carried complex over a chain of the base when oriented bistellar steps lead
from it to a presentation of the carried complex whose chain lies over that chain.  Starring an
edge and renaming the vertices keep this in both directions, so linked complexes share it.

* `DouglasReutter.SingularPachner.IsGoodComplex`: good complexes.
* `DouglasReutter.SingularPachner.Reaches`: the property.
* `DouglasReutter.SingularPachner.exists_chain_of_linked`: linked complexes share it.
-/

open Canon Canon.Pachner Function

namespace DouglasReutter.SingularPachner

variable {U : Type*} [LinearOrder U] {A B : Set (Finset U)} {F : Finset (Finset U)}
  {S : Finset U} {x : OrientedComplex} {c : (Fin 5 → U) →₀ ℤ}

/-- The faces of good 4-simplices and isolated points. -/
def IsGoodComplex (A : Set (Finset U)) : Prop :=
  ∃ (F : Finset (Finset U)) (S : Finset U),
    IsGoodFacets F ∧ (∀ z ∈ S, ∀ f ∈ F, z ∉ f) ∧ A = withPoints F S

omit [LinearOrder U] in
/-- A cycle of the 4-simplices is one of the complex with points added. -/
theorem isCycle_withPoints [DecidableEq U] {m : ℕ} {d : (Fin (m + 1) → U) →₀ ℤ}
    (hd : Stellar.IsCycle (complexOf F) d) (S : Finset U) :
    Stellar.IsCycle (withPoints F S) d :=
  hd.mono fun s hs => Or.inl (hd.image_mem s hs)

/-- The chain of a presented good complex has signs and is a cycle. -/
theorem Presents.exists_isSignChain (h : Presents x (withPoints F S) c) (hF : IsGoodFacets F) :
    Stellar.IsCycle (complexOf F) c ∧ ∃ σ, IsCoherent F σ ∧ IsSignChain F σ c := by
  obtain ⟨hc, hu⟩ := h.isCycle
  obtain ⟨σ, hσ⟩ :=
    Canon.Pachner.exists_isSignChain hF.card_eq hc fun f hf => hu f hf (hF.card_eq f hf)
  exact ⟨hc, σ, hσ.isCoherent hF.toPseudo hc, hσ⟩

/-- The chain of a presented good complex is a cycle on it. -/
theorem IsGoodComplex.isCycle (hA : IsGoodComplex A) (h : Presents x A c) :
    Stellar.IsCycle A c := by
  obtain ⟨F, S, -, -, rfl⟩ := hA
  exact isCycle_withPoints h.isCycle.1 S

omit [LinearOrder U] in
/-- Renamed faces of 4-simplices and points. -/
theorem image_withPoints [DecidableEq U] {W : Type*} [DecidableEq W] (e : U → W)
    (F : Finset (Finset U)) (S : Finset U) :
    Finset.image e '' withPoints F S = withPoints (F.image (Finset.image e)) (S.image e) := by
  rw [withPoints, Set.image_union, ← complexOf_image, Set.image_image, withPoints,
    Finset.coe_image, Set.image_image]
  simp only [Finset.image_singleton]

/-- A renamed good complex is good. -/
theorem IsGoodComplex.image (hA : IsGoodComplex A) {W : Type*} [LinearOrder W] {e : U → W}
    (he : Set.InjOn e (Stellar.verts A)) : IsGoodComplex (Finset.image e '' A) := by
  obtain ⟨F, S, hF, hS, rfl⟩ := hA
  have hv : ∀ f ∈ F, ↑f ⊆ Stellar.verts (withPoints F S) := fun f hf a ha =>
    ⟨f, Or.inl (mem_complexOf hf), ha⟩
  refine ⟨_, _, hF.image he hv, fun z hz f hf hzf => ?_, image_withPoints e F S⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨f₀, hf₀, rfl⟩ := Finset.mem_image.1 hf
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hzf
  have hva : a ∈ Stellar.verts (withPoints F S) :=
    ⟨{a}, Or.inr ⟨a, ha, rfl⟩, Finset.mem_singleton_self a⟩
  exact hS a ha f₀ hf₀ (he (hv f₀ hf₀ hb) hva hba ▸ hb)

/-- **Starring an edge is a chain of oriented steps.** -/
theorem exists_presents_starChain [Countable U] {u v w : U} (hF : IsGoodFacets F)
    (hS : ∀ z ∈ S, ∀ g ∈ starFacets F u v w, z ∉ g) (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hw : ∀ f ∈ F, w ∉ f) (hedge : ∃ f ∈ F, {u, v} ⊆ f) (hx : Presents x (withPoints F S) c) :
    IsGoodFacets (starFacets F u v w) ∧
      ∃ y, Presents y (withPoints (starFacets F u v w) S) (Stellar.starChain u v w c) ∧
        Relation.ReflTransGen TwoWayStep x y := by
  obtain ⟨-, σ, hco, hσ⟩ := hx.exists_isSignChain hF
  obtain ⟨-, -, y, d, hy, hd, hxy⟩ := exists_presents_of_transGen
    (hF.transGen_starFacets huv hw hedge hco) hS hF.toPseudo hco hx hσ
  cases isSignChain_unique hd (hσ.starChain huv hwu hwv hw)
  exact ⟨(hF.star huv hw hedge hco).1, y, hy, hxy⟩

/-- A good complex starred at an edge was good before, with the same points. -/
theorem exists_withPoints_of_starEdge {u v w : U} {G : Finset (Finset U)}
    (hA : Stellar.IsComplex A) (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hw : w ∉ Stellar.verts A) (hedge : {u, v} ∈ A) (hG : IsGoodFacets G)
    (hS : ∀ z ∈ S, ∀ g ∈ G, z ∉ g) (h : Stellar.starEdge u v w A = withPoints G S) :
    ∃ F, IsGoodFacets F ∧ (∀ z ∈ S, ∀ f ∈ F, z ∉ f) ∧ (∀ f ∈ F, w ∉ f) ∧
      (∃ f ∈ F, {u, v} ⊆ f) ∧ starFacets F u v w = G ∧ A = withPoints F S := by
  classical
  have fresh : ∀ s ∈ A, w ∉ s := fun s hs hws => hw ⟨s, hs, hws⟩
  have hmem : ∀ t, t ∈ withPoints G S ↔
      ¬{u, v} ⊆ t ∧ (if w ∈ t then t.erase w ∪ {u, v} else t) ∈ A := fun t => by rw [← h]; rfl
  -- the points avoid the edge and the new vertex
  have hends : ∀ z ∈ S, z ≠ u ∧ z ≠ v ∧ z ≠ w := by
    have hwx : ∀ a ∈ ({u, v} : Finset U), ∀ z ∈ S, z ≠ a ∧ z ≠ w := by
      intro a ha z hz
      have haw : w ≠ a := by
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hwu
        · exact Finset.mem_singleton.1 ha ▸ hwv
      have hs : ({w, a} : Finset U) ∈ withPoints G S := by
        refine (hmem _).2 ⟨fun hsub => ?_, ?_⟩
        · have hu := hsub (by simp : u ∈ ({u, v} : Finset U))
          have hv := hsub (by simp : v ∈ ({u, v} : Finset U))
          simp only [Finset.mem_insert, Finset.mem_singleton, hwu.symm, hwv.symm, false_or]
            at hu hv
          exact huv (hu.trans hv.symm)
        · rw [if_pos (Finset.mem_insert_self w _), Finset.erase_insert (by simp [haw])]
          rwa [Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 ha)]
      obtain ⟨g, hg, hsub⟩ := (mem_withPoints_iff_of_two_le (Finset.card_pair haw).ge).1 hs
      exact ⟨fun e => hS z hz g hg (hsub (by simp [e])),
        fun e => hS z hz g hg (hsub (by simp [e]))⟩
    exact fun z hz => ⟨(hwx u (by simp) z hz).1, (hwx v (by simp) z hz).1,
      (hwx u (by simp) z hz).2⟩
  -- a member of the complex through a point is that point
  have halone : ∀ s ∈ A, ∀ z ∈ S, z ∈ s → s = {z} := by
    intro s hs z hz hzs
    obtain ⟨hzu, hzv, hzw⟩ := hends z hz
    have key : ∀ t ∈ withPoints G S, z ∈ t → t = {z} := by
      rintro t ((rfl | ⟨g, hg, htg⟩) | ⟨a, ha, rfl⟩) hzt
      · exact absurd hzt (Finset.notMem_empty z)
      · exact absurd (htg hzt) (hS z hz g hg)
      · rw [Finset.mem_singleton.1 hzt]
    by_cases hsub : {u, v} ⊆ s
    · exfalso
      have hu : u ∈ s := hsub (by simp)
      have ht : insert w (s.erase u) ∈ withPoints G S := by
        refine (hmem _).2 ⟨fun hsub' => ?_, ?_⟩
        · simpa [hwu.symm] using hsub' (by simp : u ∈ ({u, v} : Finset U))
        · rw [if_pos (Finset.mem_insert_self _ _),
            Finset.erase_insert fun h => fresh s hs (Finset.mem_of_mem_erase h)]
          refine hA.mono hs fun a ha => (Finset.mem_union.1 ha).elim Finset.mem_of_mem_erase
            fun ha => hsub ha
      have he := key _ ht (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hzu, hzs⟩))
      exact hzw (Finset.mem_singleton.1 (he ▸ Finset.mem_insert_self w _)).symm
    · exact key s ((hmem s).2 ⟨hsub, by rwa [if_neg (fresh s hs)]⟩) hzs
  have hsing : ∀ z ∈ S, ({z} : Finset U) ∈ A := fun z hz => by
    have := ((hmem {z}).1 (Or.inr ⟨z, hz, rfl⟩)).2
    rwa [if_neg (by simpa using (hends z hz).2.2.symm)] at this
  set A' := {s ∈ A | ∀ z ∈ s, z ∉ S}
  have hA' : Stellar.IsComplex A' :=
    ⟨hA.finite.subset (Set.sep_subset _ _), ⟨hA.empty_mem, by simp⟩,
      fun hs hts => ⟨hA.mono hs.1 hts, fun z hz => hs.2 z (hts hz)⟩⟩
  have hedge' : {u, v} ∈ A' := ⟨hedge, fun z hz hzS => by
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact (hends _ hzS).1 rfl
    · exact (hends _ hzS).2.1 (Finset.mem_singleton.1 hz)⟩
  have hw' : w ∉ Stellar.verts A' := fun ⟨s, hs, hws⟩ => hw ⟨s, hs.1, hws⟩
  have hstar : Stellar.starEdge u v w A' = complexOf G := by
    ext t
    constructor
    · rintro ⟨ht, htA, hav⟩
      rcases (hmem t).2 ⟨ht, htA⟩ with hc | ⟨z, hz, rfl⟩
      · exact hc
      · refine absurd hz (hav z ?_)
        rw [if_neg (by simpa using (hends z hz).2.2.symm)]
        exact Finset.mem_singleton_self z
    · intro ht
      obtain ⟨h1, h2⟩ := (hmem t).1 (Or.inl ht)
      refine ⟨h1, h2, fun z hz hzS => ?_⟩
      obtain ⟨hzu, hzv, -⟩ := hends z hzS
      have hzt : z ∈ t := by
        split_ifs at hz
        · exact Finset.mem_of_mem_erase
            ((Finset.mem_union.1 hz).resolve_right (by simp [hzu, hzv]))
        · exact hz
      rcases ht with rfl | ⟨g, hg, htg⟩
      · exact Finset.notMem_empty z hzt
      · exact hS z hzS g hg (htg hzt)
  obtain ⟨F, hFA, h5, hwF, hedgeF, rfl⟩ :=
    exists_complexOf_of_starEdge hA' huv hw' hedge' hG.toPseudo hstar
  refine ⟨F, IsGoodFacets.of_starFacets huv hwF h5 hG, fun z hz f hf hzf => ?_, hwF, hedgeF, rfl,
    ?_⟩
  · exact (hFA ▸ mem_complexOf hf : f ∈ A').2 z hzf hz
  · refine Set.ext fun s => ⟨fun hs => ?_, ?_⟩
    · by_cases hex : ∃ z ∈ S, z ∈ s
      · obtain ⟨z, hz, hzs⟩ := hex
        exact Or.inr ⟨z, hz, (halone s hs z hz hzs).symm⟩
      · exact Or.inl (hFA.symm ▸ ⟨hs, fun z hz hzS => hex ⟨z, hzS, hz⟩⟩)
    · rintro (hs | ⟨z, hz, rfl⟩)
      · exact (hFA ▸ hs : s ∈ A').1
      · exact hsing z hz

variable {Z : Type*} [DecidableEq Z] {car : U → Finset Z} {K : Set (Finset Z)} {φ : U → Z}
  {z : (Fin 5 → Z) →₀ ℤ}

/-- Oriented bistellar steps, each reversible, lead from `x` to a presentation of the good
complex `A` whose chain lies over `z`. -/
def Reaches (φ : U → Z) (z : (Fin 5 → Z) →₀ ℤ) (x : OrientedComplex) (A : Set (Finset U)) :
    Prop :=
  IsGoodComplex A ∧ ∃ y d, Presents y A d ∧ Stellar.push φ d = z ∧
    Relation.ReflTransGen TwoWayStep x y

/-- Starring an edge keeps what is reached. -/
theorem reaches_starEdge_iff [Countable U] (hK : ∀ M ∈ K, M.card ≤ 4 + 1)
    (hφ : ∀ y, φ y ∈ car y) {u v w : U} (hA : Stellar.IsComplex A) (huv : u ≠ v) (hwu : w ≠ u)
    (hwv : w ≠ v) (hw : w ∉ Stellar.verts A) (hcw : car u ∪ car v ⊆ car w)
    (hc' : Stellar.Carried car K (Stellar.starEdge u v w A)) :
    Reaches φ z x (Stellar.starEdge u v w A) ↔ Reaches φ z x A := by
  by_cases hedge : {u, v} ∈ A
  swap
  · rw [Stellar.starEdge_eq_self (fun s hs hsub => hedge (hA.mono hs hsub)) hw]
  set π := update id w u
  have hpush : ∀ {d : (Fin 5 → U) →₀ ℤ}, Stellar.IsCycle (Stellar.starEdge u v w A) d →
      Stellar.push φ d = Stellar.push φ (Stellar.push π d) := fun {d} hd => by
    rw [Stellar.push_push]
    refine hd.push_eq_push hK hc' (fun y _ => hφ y) fun y _ => ?_
    rcases eq_or_ne y w with rfl | hy
    · simpa [π] using hcw (Finset.mem_union_left _ (hφ u))
    · simpa [π, update_of_ne hy] using hφ y
  have hπ : ∀ {c : (Fin 5 → U) →₀ ℤ}, Stellar.IsCycle A c →
      Stellar.push π (Stellar.starChain u v w c) = c := fun {c} hc => by
    rw [Stellar.IsCycle.push_starChain hc huv (by simp [π, update_of_ne hwu.symm])]
    conv_rhs => rw [← Stellar.push_id c]
    exact Stellar.push_congr fun s hs => funext fun i => update_of_ne
      (fun e => hw ⟨_, hc.image_mem s hs, Finset.mem_image.2 ⟨i, Finset.mem_univ i, e⟩⟩) _ _
  have sym : ∀ {a b : OrientedComplex}, Relation.ReflTransGen TwoWayStep a b →
      Relation.ReflTransGen TwoWayStep b a := fun {a b} h => by
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact ih.head ⟨hs.2, hs.1⟩
  constructor
  · rintro ⟨⟨G, S, hG, hS, heq⟩, y, d, hy, hz, hxy⟩
    obtain ⟨F, hF, hSF, hwF, hedgeF, rfl, rfl⟩ :=
      exists_withPoints_of_starEdge hA huv hwu hwv hw hedge hG hS heq
    rw [heq] at hy
    obtain ⟨hd, hu⟩ := hy.isCycle
    have hd₂ : Stellar.IsCycle (Stellar.starEdge u v w (complexOf F)) d :=
      complexOf_starFacets huv hwF ▸ hd
    have hFc : Stellar.IsComplex (complexOf F) :=
      ⟨hA.finite.subset Set.subset_union_left, Or.inl rfl,
        fun {s t} hs hts => hs.elim
          (fun e => Or.inl (Finset.subset_empty.1 (e ▸ hts)))
          fun ⟨f, hf, hsf⟩ => Or.inr ⟨f, hf, hts.trans hsf⟩⟩
    have hc := Stellar.IsCycle.push_update hd₂ hFc
    obtain ⟨σ, hσ⟩ := Canon.Pachner.exists_isSignChain hF.card_eq hc
      (isUnit_push_update hF.card_eq huv hwu hwv hwF hd fun g hg => hu g hg (hG.card_eq g hg))
    obtain ⟨y₀, c₀, hy₀, hc₀⟩ := exists_presents hF.toPseudo (hσ.isCoherent hF.toPseudo hc) S
    cases isSignChain_unique hc₀ hσ
    obtain ⟨-, y₁, hy₁, hch⟩ := exists_presents_starChain hF hS huv hwu hwv hwF hedgeF hy₀
    have hcA := isCycle_withPoints hc S
    have hdA : Stellar.IsCycle (Stellar.starEdge u v w (withPoints F S)) d :=
      heq ▸ isCycle_withPoints hd S
    have hdim : ∀ s ∈ withPoints F S, s.card ≤ 4 + 1 := by
      rintro s ((rfl | ⟨f, hf, hs⟩) | ⟨a, -, rfl⟩)
      · simp
      · exact (Finset.card_le_card hs).trans (hF.card_eq f hf).le
      · simp
    have hd' : Stellar.starChain u v w (Stellar.push π d) = d :=
      (Stellar.IsCycle.bijOn_push_update hA hdim huv hwu hwv hw).injOn
        (hcA.starChain huv hwu hwv hw) hdA (hπ hcA)
    rw [hd'] at hy₁
    refine ⟨⟨F, S, hF, hSF, rfl⟩, y₀, _, hy₀, (hpush hdA).symm.trans hz, ?_⟩
    exact (hxy.tail (hy.twoWayStep hy₁ (Or.inl rfl) fun _ _ _ => rfl)).trans (sym hch)
  · rintro ⟨⟨F, S, hF, hS, rfl⟩, y, c, hy, hz, hxy⟩
    have hwF : ∀ f ∈ F, w ∉ f := fun f hf hwf => hw ⟨f, Or.inl (mem_complexOf hf), hwf⟩
    have hedgeF : ∃ f ∈ F, {u, v} ⊆ f :=
      (mem_withPoints_iff_of_two_le (Finset.card_pair huv).ge).1 hedge
    have hwS : w ∉ S := fun h => hw ⟨{w}, Or.inr ⟨w, h, rfl⟩, Finset.mem_singleton_self w⟩
    have hS' : ∀ a ∈ S, ∀ g ∈ starFacets F u v w, a ∉ g := by
      intro a ha g hg hag
      have hmem : ∀ f ∈ F, ∀ b, a ∈ insert w (f.erase b) → False := fun f hf b h =>
        (Finset.mem_insert.1 h).elim (fun e => hwS (e ▸ ha))
          fun h => hS a ha f hf (Finset.mem_of_mem_erase h)
      rcases mem_starFacets.1 hg with ⟨hgF, -⟩ | ⟨f, hf, -, rfl | rfl⟩
      exacts [hS a ha g hgF hag, hmem f hf u hag, hmem f hf v hag]
    obtain ⟨hG, y', hy', hch⟩ := exists_presents_starChain hF hS' huv hwu hwv hwF hedgeF hy
    have heq : withPoints (starFacets F u v w) S = Stellar.starEdge u v w (withPoints F S) := by
      have hpts : Stellar.starEdge u v w ((fun a => {a}) '' (S : Set U)) =
          (fun a => {a}) '' (S : Set U) := by
        refine Stellar.starEdge_eq_self ?_ ?_
        · rintro _ ⟨a, ha, rfl⟩ hsub
          have hu := Finset.mem_singleton.1 (hsub (by simp : u ∈ ({u, v} : Finset U)))
          exact huv (hu.trans (Finset.mem_singleton.1
            (hsub (by simp : v ∈ ({u, v} : Finset U)))).symm)
        · rintro ⟨_, ⟨a, ha, rfl⟩, hwa⟩
          exact hwS (Finset.mem_singleton.1 hwa ▸ ha)
      rw [withPoints, withPoints, Stellar.starEdge_union, complexOf_starFacets huv hwF, hpts]
    have hc := isCycle_withPoints hy.isCycle.1 S
    have hd := hc.starChain huv hwu hwv hw
    rw [← heq]
    exact ⟨⟨_, S, hG, hS', rfl⟩, y', _, hy', by rw [hpush hd, hπ hc, hz], hxy.trans hch⟩

/-- Renaming with growing carriers keeps what is reached. -/
theorem reaches_image_iff (hK : ∀ M ∈ K, M.card ≤ 4 + 1) (hφ : ∀ y, φ y ∈ car y) {e : U → U}
    (he : Set.InjOn e (Stellar.verts A)) (hcar : ∀ y ∈ Stellar.verts A, car y ⊆ car (e y))
    (hc' : Stellar.Carried car K (Finset.image e '' A)) :
    Reaches φ z x (Finset.image e '' A) ↔ Reaches φ z x A := by
  constructor
  · rintro ⟨hgood, y, d, hy, hz, hxy⟩
    rcases isEmpty_or_nonempty U with hU | hU
    · have he' : e = id := funext fun a => isEmptyElim a
      subst he'
      simp only [Finset.image_id, Set.image_id'] at hgood hy
      exact ⟨hgood, y, d, hy, hz, hxy⟩
    set g := invFunOn e (Stellar.verts A)
    have hge : ∀ a ∈ Stellar.verts A, g (e a) = a := fun a ha => he.leftInvOn_invFunOn ha
    have hvert : ∀ b ∈ Stellar.verts (Finset.image e '' A), ∃ a ∈ Stellar.verts A, e a = b := by
      rintro b ⟨_, ⟨r, hr, rfl⟩, hb⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      exact ⟨a, ⟨r, hr, ha⟩, rfl⟩
    have hg : Set.InjOn g (Stellar.verts (Finset.image e '' A)) := fun b hb b' hb' h => by
      obtain ⟨a, ha, rfl⟩ := hvert b hb
      obtain ⟨a', ha', rfl⟩ := hvert b' hb'
      rw [hge a ha, hge a' ha'] at h
      rw [h]
    have hA' : Finset.image g '' (Finset.image e '' A) = A := by
      rw [Set.image_image]
      conv_rhs => rw [← Set.image_id A]
      refine Set.image_congr fun s hs => ?_
      rw [id, Finset.image_image]
      conv_rhs => rw [← Finset.image_id (s := s)]
      exact Finset.image_congr fun a ha => hge a ⟨s, hs, ha⟩
    have hgood' := hgood.image hg
    have hy' := hy.image hg
    rw [hA'] at hgood' hy'
    have hd := hgood.isCycle hy
    have hed : Stellar.push e (Stellar.push g d) = d := by
      rw [Stellar.push_push]
      conv_rhs => rw [← Stellar.push_id d]
      refine Stellar.push_congr fun s hs => funext fun i => ?_
      obtain ⟨a, ha, hai⟩ := hvert (s i)
        ⟨_, hd.image_mem s hs, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
      simp only [comp_apply, id, ← hai, hge a ha]
    refine ⟨hgood', y, _, hy', ?_, hxy⟩
    rw [← push_eq_push_image (hgood'.isCycle hy') he hcar hK hc' hφ, hed, hz]
  · rintro ⟨hgood, y, c, hy, hz, hxy⟩
    exact ⟨hgood.image he, y, _, hy.image he,
      by rw [push_eq_push_image (hgood.isCycle hy) he hcar hK hc' hφ, hz], hxy⟩

/-- Linked complexes share what is reached. -/
theorem reaches_iff_of_linked [Countable U] (hK : ∀ M ∈ K, M.card ≤ 4 + 1)
    (hφ : ∀ y, φ y ∈ car y) (h : Stellar.Linked car K A B) :
    Reaches φ z x A ↔ Reaches φ z x B := by
  induction h with
  | rel A B hstep =>
    cases hstep with
    | edge u v w hA huv hwu hwv hw hcw hc hc' =>
      exact (reaches_starEdge_iff hK hφ hA huv hwu hwv hw hcw.ge hc').symm
    | rename e hA he hcar hc hc' =>
      exact (reaches_image_iff hK hφ he (fun x hx => (hcar x hx).ge) hc').symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Oriented bistellar steps along linked complexes.** -/
theorem exists_chain_of_linked [Countable U] (hK : ∀ M ∈ K, M.card ≤ 4 + 1)
    (hφ : ∀ y, φ y ∈ car y) (h : Stellar.Linked car K A B) (hgood : IsGoodComplex A)
    (hx : Presents x A c) :
    ∃ y d, Presents y B d ∧ Stellar.IsCycle B d ∧ Stellar.push φ d = Stellar.push φ c ∧
      Relation.ReflTransGen AbstractSimplicialComplex.IsOrientedBistellarStep x y := by
  obtain ⟨hgoodB, y, d, hy, hz, hxy⟩ :=
    (reaches_iff_of_linked (z := Stellar.push φ c) hK hφ h).1 ⟨hgood, x, c, hx, rfl, .refl⟩
  exact ⟨y, d, hy, hgoodB.isCycle hy, hz,
    Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ hxy⟩

end DouglasReutter.SingularPachner
