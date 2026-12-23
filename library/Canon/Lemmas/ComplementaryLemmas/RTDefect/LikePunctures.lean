/-
Every map of a decorated sphere can be moved until it keeps the punctures.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.JoinedPunctures
import Canon.Lemmas.ComplementaryLemmas.RTDefect.SphereCharts
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallPieces

/-!
# Maps of decorated spheres and punctures

The punctures on the walls of a drawn sphere belong to the drawing alone, so a map of the decorated
sphere to itself need not keep them.  If like walls have like punctures, every map can be moved
along the walls until it carries all punctures to like ones.

## Main results

* `ComplementaryLemmas.RTDefect.exists_isotopic_like`: the isotopy.
-/

open CategoryTheory hiding IsPreconnected
open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect Homeomorph
open FurtherNotions.RTDefect FurtherTheory FurtherTheory.RTDefect MonoidalCategory TensorCat

noncomputable section

universe v

namespace ComplementaryLemmas.RTDefect

theorem isotopicThrough_mono {X : Type*} [TopologicalSpace X] {G G' : Subgroup (X ≃ₜ X)}
    (h : G ≤ G') {f g : X ≃ₜ X} (hfg : IsotopicThrough G f g) : IsotopicThrough G' f g := by
  obtain ⟨F, h₀, h₁, hF⟩ := isotopicThrough_iff.1 hfg
  exact isotopicThrough_iff.2 ⟨F, h₀, h₁, fun t => (hF t).imp fun _ hk => ⟨h hk.1, hk.2⟩⟩

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}

section Component

variable {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {f g : S.Space ≃ₜ S.Space}

theorem image_wallPoints (hf : f ∈ decoratedGroup S) : f '' wallPoints S = wallPoints S := by
  refine Subset.antisymm ?_ fun y hy => ⟨f.symm y, ?_, f.apply_symm_apply y⟩
  · rintro _ ⟨x, ⟨w, hw⟩, rfl⟩
    exact ⟨w, (hf.1 x).trans hw⟩
  · obtain ⟨w, hw⟩ := hy
    exact ⟨w, by rw [← hf.1, f.apply_symm_apply, hw]⟩

theorem image_component (hf : f ∈ decoratedGroup S) {x : S.Space} (hx : x ∈ wallPoints S) :
    f '' connectedComponentIn (wallPoints S) x = connectedComponentIn (wallPoints S) (f x) := by
  rw [f.image_connectedComponentIn hx, image_wallPoints hf]

/-- An isotopy moves the points of walls on their walls. -/
theorem connectedComponentIn_eq_of_isotopicThrough (h : IsotopicThrough (decoratedGroup S) f g)
    {x : S.Space} (hx : x ∈ wallPoints S) : connectedComponentIn (wallPoints S) (f x) =
      connectedComponentIn (wallPoints S) (g x) := by
  obtain ⟨F, h₀, h₁, hF⟩ := isotopicThrough_iff.1 h
  have hc : Continuous fun t => F (t, x) := by fun_prop
  refine connectedComponentIn_eq ((isPreconnected_range hc).subset_connectedComponentIn ⟨0, h₀ x⟩ ?_
    ⟨1, h₁ x⟩)
  rintro _ ⟨t, rfl⟩
  obtain ⟨k, hk, hk'⟩ := hF t
  change F (t, x) ∈ _
  rw [← hk', ← image_wallPoints hk]
  exact mem_image_of_mem k hx

end Component

/-- **Maps and punctures.**  Every map of a decorated sphere with like walls to itself is isotopic
to one that carries punctures to like punctures. -/
theorem exists_isotopic_like (like : HasLikeWalls d.around d.sphere d.strand)
    {f : d.sphere.Space ≃ₜ d.sphere.Space} (hf : f ∈ decoratedGroup d.sphere) :
    ∃ g, IsotopicThrough (decoratedGroup d.sphere) f g ∧ ∀ q : Puncture d.marks,
      ∃ q' : Puncture d.marks, q'.1 = q.1 ∧ d.strand q'.1 q'.2 = d.strand q.1 q.2 ∧
        ∀ x, d.sphere.support x.1 = {(d.marks q.1)[q.2]} →
          d.sphere.support (g x).1 = {(d.marks q'.1)[q'.2]} := by
  have hF := frontier_sphere d
  set W := wallPoints d.sphere
  let own (q : Puncture d.marks) : Prop := (d.strand q.1 q.2).isRight
  -- the points of the punctures
  choose pt hpt using exists_support_eq_mark d
  have hown {q : Puncture d.marks} (hq : own q) : ∃ w : WallLabel P,
      d.sphere.label {(d.marks q.1)[q.2]} = some ⟨2, w⟩ := by
    rcases label_mark d q with ⟨x, h, -⟩ | ⟨w, -, h⟩
    · simp only [own, h] at hq
      simp at hq
    · exact ⟨_, h⟩
  have hptW {q : Puncture d.marks} (hq : own q) : pt q ∈ W := by
    obtain ⟨w, hw⟩ := hown hq
    exact ⟨w, by rw [labelAt, hpt, hw]⟩
  have hon (q : Puncture d.marks) : IsOn d.sphere q (d.sphere.support (pt q).1) :=
    ⟨_, by rw [hpt]; exact Finset.mem_singleton_self _, .refl⟩
  -- where they go
  have hE (A : Set d.sphere.Space) : ∃ e : Equiv.Perm (Puncture d.marks), ∀ x ∈ W,
      connectedComponentIn W x = A → ∀ q, IsOn d.sphere q (d.sphere.support x.1) → own q →
        IsOn d.sphere (e q) (d.sphere.support (f x).1) ∧ own (e q) ∧ (e q).1 = q.1 ∧
          d.strand (e q).1 (e q).2 = d.strand q.1 q.2 ∧ ∀ q' m m',
            IsOn d.sphere q' (d.sphere.support x.1) → own q' →
              IsJoined d.around d.sphere q q' m m' →
                IsJoined d.around d.sphere (e q) (e q') m m' := by
    by_cases h : ∃ x ∈ W, connectedComponentIn W x = A
    swap
    · exact ⟨1, fun x hx hxA => (h ⟨x, hx, hxA⟩).elim⟩
    obtain ⟨x₀, hx₀, rfl⟩ := h
    obtain ⟨w, hw⟩ := hx₀
    have hfw : d.sphere.labelAt (f x₀) = some ⟨2, w⟩ := (hf.1 x₀).trans hw
    have hown (t : Finset ℕ) : (∀ q, IsOn d.sphere q t → IsOn d.sphere q t ∧ own q) ↔
        ∀ q, IsOn d.sphere q t → own q :=
      ⟨fun h q hq => (h q hq).2, fun h q hq => ⟨hq, h q hq⟩⟩
    have hcl : closure (connectedComponentIn W x₀) ⊆ W ↔
        closure (connectedComponentIn W (f x₀)) ⊆ W := by
      rw [← image_component hf ⟨w, hw⟩, ← f.image_closure, ← image_subset_image_iff f.injective,
        image_wallPoints hf]
    obtain ⟨e, he⟩ := like _ _ w hw hfw ((hown _).trans ((forall_isRight_iff d ⟨w, hw⟩).trans
      (hcl.trans ((forall_isRight_iff d ⟨w, hfw⟩).symm.trans (hown _).symm))))
    refine ⟨e, fun x hx hxA q hq ho => ?_⟩
    have hx₀ (q : Puncture d.marks) : IsOn d.sphere q (d.sphere.support x.1) ↔
        IsOn d.sphere q (d.sphere.support x₀.1) :=
      isOn_iff_of_isPreconnected hF isPreconnected_connectedComponentIn
        (connectedComponentIn_subset W x₀) (hxA ▸ mem_connectedComponentIn hx)
        (mem_connectedComponentIn ⟨w, hw⟩)
    have hfx₀ (q : Puncture d.marks) : IsOn d.sphere q (d.sphere.support (f x).1) ↔
        IsOn d.sphere q (d.sphere.support (f x₀).1) := by
      refine isOn_iff_of_isPreconnected hF isPreconnected_connectedComponentIn
        (connectedComponentIn_subset W (f x₀)) ?_ (mem_connectedComponentIn ⟨w, hfw⟩)
      rw [← image_component hf ⟨w, hw⟩]
      exact mem_image_of_mem f (hxA ▸ mem_connectedComponentIn hx)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := he q ⟨(hx₀ q).1 hq, ho⟩
    exact ⟨(hfx₀ _).2 h₁.1, h₁.2, h₂, h₃, fun q' m m' hq' ho' => h₄ q' m m' ⟨(hx₀ q').1 hq', ho'⟩⟩
  choose e he using hE
  let τ (q : Puncture d.marks) : Puncture d.marks := e (connectedComponentIn W (pt q)) q
  have hτ {q} (hq : own q) := he _ (pt q) (hptW hq) rfl q (hon q) hq
  have hcomp {q} {x : d.sphere.Space} (hq : own q) (hx : x ∈ W)
      (h : IsOn d.sphere q (d.sphere.support x.1)) : pt q ∈ connectedComponentIn W x := by
    obtain ⟨w, hw⟩ := hx
    exact mem_connectedComponentIn_of_mem_closure (hptW hq) (mem_closure_of_isOn hw h (hpt q))
  have hfW {x : d.sphere.Space} (hx : x ∈ W) : f x ∈ W := hx.imp fun w hw => (hf.1 x).trans hw
  have hptτ {q} (hq : own q) :
      connectedComponentIn W (f (pt q)) = connectedComponentIn W (pt (τ q)) :=
    connectedComponentIn_eq (hcomp (hτ hq).2.1 (hfW (hptW hq)) (hτ hq).1)
  have hcc {q q'} (hq : own q) (hq' : own q')
      (h : connectedComponentIn W (f (pt q)) = connectedComponentIn W (f (pt q'))) :
      connectedComponentIn W (pt q) = connectedComponentIn W (pt q') := by
    rw [← image_component hf (hptW hq), ← image_component hf (hptW hq')] at h
    exact f.injective.image_injective h
  have hinj {q q'} (hq : own q) (hq' : own q') (h : τ q = τ q') : q = q' := by
    have hc := hcc hq hq' ((hptτ hq).trans (h ▸ (hptτ hq').symm))
    simp only [τ, hc] at h
    exact (e _).injective h
  -- a map that carries as many punctures as possible to their places
  obtain ⟨A, ⟨g, hg, hgA⟩, hA⟩ := (Set.toFinite {A : Set (Puncture d.marks) |
    ∃ g, IsotopicThrough (decoratedGroup d.sphere) f g ∧
      ∀ q ∈ A, own q → g (pt q) = pt (τ q)}).exists_maximal ⟨∅, f, .refl hf, fun _ h => h.elim⟩
  have hAtop : ∀ q, own q → q ∈ A := by
    by_contra! ⟨q₁, hq₁, hq₁A⟩
    let B : Set (Puncture d.marks) := {q | q ∈ A ∧ own q}
    obtain ⟨q', hq', hq'A, D, hD, hDW, hDF, hgD, hτD⟩ : ∃ q', own q' ∧ q' ∉ A ∧
        ∃ D, _root_.IsPreconnected D ∧ D ⊆ W ∧ Disjoint D ((fun q => pt (τ q)) '' B) ∧
          g (pt q') ∈ D ∧ pt (τ q') ∈ D := by
      have hgc {q} (hq : own q) :
          connectedComponentIn W (f (pt q)) = connectedComponentIn W (g (pt q)) :=
        connectedComponentIn_eq_of_isotopicThrough hg (hptW hq)
      have hgW {x : d.sphere.Space} (hx : x ∈ W) : g x ∈ W :=
        hx.imp fun w hw => (hg.mem_right.1 x).trans hw
      by_cases h₀ : ∃ q₀ ∈ B, connectedComponentIn W (pt q₀) = connectedComponentIn W (pt q₁)
      swap
      · -- the first puncture of its wall
        refine ⟨q₁, hq₁, hq₁A, _, isPreconnected_connectedComponentIn,
          connectedComponentIn_subset W (g (pt q₁)), disjoint_left.2 ?_,
          mem_connectedComponentIn (hgW (hptW hq₁)), ?_⟩
        · rintro _ hD ⟨a, ha, rfl⟩
          exact h₀ ⟨a, ha, hcc ha.2 hq₁ ((hptτ ha.2).trans ((connectedComponentIn_eq hD).symm.trans
            (hgc hq₁).symm))⟩
        · rw [← hgc hq₁, hptτ hq₁]
          exact mem_connectedComponentIn (hptW (hτ hq₁).2.1)
      -- a puncture next to one that is in its place
      obtain ⟨q₀, hq₀, hc₀⟩ := h₀
      have hson {q a b : Puncture d.marks} (ha : own a) (hb : own b)
          (h : connectedComponentIn W (pt a) = connectedComponentIn W (pt b))
          (hq : IsOn d.sphere q (d.sphere.support (pt a).1)) :
          IsOn d.sphere q (d.sphere.support (pt b).1) :=
        (isOn_iff_of_isPreconnected hF isPreconnected_connectedComponentIn
          (connectedComponentIn_subset W (pt b)) (h ▸ mem_connectedComponentIn (hptW ha))
          (mem_connectedComponentIn (hptW hb))).1 hq
      obtain ⟨w₁, hw₁⟩ := hptW hq₁
      obtain ⟨q, hqA, q', hq'A, ⟨hqt, hq⟩, ⟨hqt', hq'⟩, m, m', hjoin⟩ := exists_isJoined d hw₁
        (hson hq₀.2 hq₁ hc₀ (hon q₀)) hq₀.2 hq₀.1 (hon q₁) hq₁ hq₁A
      have hc : connectedComponentIn W (pt q) = connectedComponentIn W (pt q') :=
        (connectedComponentIn_eq (hcomp hq (hptW hq₁) hqt)).symm.trans
          (connectedComponentIn_eq (hcomp hq' (hptW hq₁) hqt'))
      have hjoin' : IsJoined d.around d.sphere (τ q) (τ q') m m' := by
        have h := (hτ hq).2.2.2.2 q' m m' (hson hq' hq hc.symm (hon q')) hq' hjoin
        simpa only [τ, hc] using h
      obtain ⟨l, u, u', hu, -, hl, hlp, hlq⟩ := hjoin
      obtain ⟨l₁, u₁, u₁', hu₁, -, hl₁, hlp₁, hlq₁⟩ := hjoin'
      have hlen : (d.around (τ q).1 (τ q).2).length = (d.around q.1 q.2).length := by
        rw [(d.isPuncture (τ q).1 (τ q).2).label_ends.length_eq, (hτ hq).2.2.2.1,
          (d.isPuncture q.1 q.2).label_ends.length_eq]
      obtain ⟨w, hw⟩ := hown (hτ hq).2.1
      obtain ⟨x, hx, hgx⟩ := exists_support_eq_pair hg.mem_right (hτ hq).2.2.1 (hτ hq).2.2.2.1 hw
        (hpt q) (by rw [hgA q hqA hq, hpt]) hu (by simpa only [hlen] using hu₁)
      have hptinj {a b : Puncture d.marks} (h : pt a = pt b) : a = b :=
        Supplements.injective_getElem d.nodup_marks (Finset.singleton_injective (by
          rw [← hpt a, ← hpt b, h]))
      have hB : g '' (pt '' B) = (fun q => pt (τ q)) '' B := by
        rw [image_image]
        exact image_congr fun a ha => hgA a ha.1 ha.2
      have h₁ := mem_connectedComponentIn_of_isPiece hl hlp hlq (F := pt '' B)
        (by rintro _ ⟨a, -, rfl⟩; exact ⟨_, ⟨a.1, List.getElem_mem _⟩, hpt a⟩) hx (hpt q')
        ⟨hptW hq', by rintro ⟨a, ha, e⟩; exact hq'A (hptinj e ▸ ha.1)⟩
      have h₂ := mem_connectedComponentIn_of_isPiece hl₁ hlp₁ hlq₁ (F := (fun q => pt (τ q)) '' B)
        (by rintro _ ⟨a, -, rfl⟩; exact ⟨_, ⟨(τ a).1, List.getElem_mem _⟩, hpt (τ a)⟩) hgx
        (hpt (τ q')) ⟨hptW (hτ hq').2.1, by
          rintro ⟨a, ha, e⟩
          exact hq'A (hinj ha.2 hq' (hptinj e) ▸ ha.1)⟩
      refine ⟨q', hq', hq'A, _, isPreconnected_connectedComponentIn,
        (connectedComponentIn_subset (W \ (fun q => pt (τ q)) '' B) (g x)).trans sdiff_subset,
        disjoint_sdiff_left.mono_left (connectedComponentIn_subset _ _), ?_, h₂⟩
      have h₃ := mem_image_of_mem g h₁
      rwa [g.image_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h₁⟩),
        image_sdiff g.injective, hB, image_wallPoints hg.mem_right] at h₃
    obtain ⟨h, hh, hh'⟩ := exists_isotopicThrough hF
      (fun t w ht => exists_isWallArc (isModelledAt_sphere d) ht) (exists_isOpenEmbedding d)
      (Set.toFinite _).isClosed hD hDW hDF hgD hτD
    refine hq'A (hA (y := insert q' A) ⟨h * g, ?_, fun a ha hao => ?_⟩ (subset_insert q' A)
      (mem_insert q' A))
    · simpa using (isotopicThrough_mono inf_le_left hh).mul hg
    · rcases mem_insert_iff.1 ha with rfl | haA
      · exact hh'
      · change h (g (pt a)) = _
        rw [hgA a haA hao]
        exact hh.mem_right.2 _ ⟨a, ⟨haA, hao⟩, rfl⟩
  refine ⟨g, hg, fun q => ?_⟩
  by_cases hq : own q
  · refine ⟨τ q, (hτ hq).2.2.1, (hτ hq).2.2.2.1, fun x hx => ?_⟩
    rw [eq_of_support_eq_singleton hx (hpt q), hgA q (hAtop q hq) hq, hpt]
  · obtain ⟨z, hz, hzl, hzo⟩ := (label_mark d q).resolve_right fun ⟨w, hw, _⟩ => hq (by
      simp only [own, hw]
      rfl)
    have hgl : d.sphere.labelAt (g (pt q)) = some ⟨1, z.1⟩ := by
      rw [hg.mem_right.1, labelAt, hpt, hzl]
    obtain ⟨v, hv⟩ : ∃ v, d.sphere.support (g (pt q)).1 = {v} := Finset.card_eq_one.1
      (le_antisymm (Nat.le_of_succ_le_succ (d.sphere.card_le hgl))
        (nonempty_of_mem_faces (g (pt q)).2.2.2.1).card_pos)
    rw [labelAt, hv] at hgl
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 (d.mem_marks v z.1 hgl)
    have ho := hg.mem_right.2.2 (pt q) z.1 (by rw [labelAt, hpt, hzl])
    rw [hv, hpt, hzo] at ho
    let q' : Puncture d.marks := ⟨_, i, hi⟩
    have hq' : (d.marks q'.1)[q'.2] = v := he
    refine ⟨q', ?_, ?_, fun x hx => ?_⟩
    · simp only [q', ho]
      cases q.1 <;> simp
    · rcases label_mark d q' with ⟨z', hz', hzl', -⟩ | ⟨w, -, hw⟩
      · rw [hq', hgl] at hzl'
        obtain rfl : z = z' := Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj hzl')).2)
        exact hz'.trans hz.symm
      · rw [hq', hgl] at hw
        simpa using congrArg Sigma.fst (Option.some.inj hw)
    · rw [eq_of_support_eq_singleton hx (hpt q), hv, hq']

end ComplementaryLemmas.RTDefect
