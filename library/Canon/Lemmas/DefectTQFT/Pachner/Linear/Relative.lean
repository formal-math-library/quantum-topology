/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.NumberedComplex
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Pulling

/-!
# Linear Pachner moves relative to the boundary

Two embedded complexes with the same boundary that cover the same set have a common subdivision in
which the boundary is not divided: the simplices of the one cut those of the other into polyhedra,
which are divided into simplices without new vertices.  So linear Pachner moves join them.

* `DefectTQFT.Linear.DividesCells.divides`: coordinates of the simplices that divide a polyhedral
  complex.
* `DefectTQFT.Linear.moves_of_bd_eq`: **the relative linear theorem of Pachner**.
-/

open Finset Function Module

namespace DefectTQFT.Linear

variable {ι V M : Type*} [Fintype ι] [Fintype V] [AddCommGroup M] [Module ℝ M]
  {f : (ι → ℝ) →ₗ[ℝ] M} {P : Set (ι → ℝ)}

omit [Fintype ι] in
/-- Convex combinations of points of a cell. -/
theorem IsPolyhedral.point_weigh_mem (h : IsPolyhedral f P) {G : Finset (ι → ℝ)} {x : ι → ℝ}
    (hx : x ∈ P) (hG : ∀ g ∈ G, g ∈ P ∧ support g ⊆ support x) {a : (ι → ℝ) → ℝ}
    (ha : ∀ g ∈ G, 0 ≤ a g) (ha₁ : ∑ g ∈ G, a g = 1) : ∑ g ∈ G, a g • g ∈ P := by
  refine h.mem x hx _ (sum_nonneg fun g hg => smul_nonneg (ha g hg) (h.nonneg g (hG g hg).1)) ?_
    fun i hi => ?_
  · rw [map_sum, sum_congr rfl fun g hg => by rw [map_smul, h.map_eq g (hG g hg).1 x hx],
      ← sum_smul, ha₁, one_smul]
  · rw [mem_support, Finset.sum_apply] at hi
    obtain ⟨g, hg, hgi⟩ := exists_ne_zero_of_sum_ne_zero hi
    exact (hG g hg).2 (right_ne_zero_of_mul hgi)

open Classical in
/-- Some coordinates of the simplices that divide a polyhedral complex, when they determine the
points of this and are barycentric coordinates in another complex. -/
theorem DividesCells.divides (h : IsPolyhedral f P) {X : Finset (Finset (ι → ℝ))}
    (hX : DividesCells P X) {K : Finset (Finset V)} {e : V → ι}
    (hP : ∀ x ∈ P, x ∘ e ∈ polyhedron K) (he : Set.InjOn (fun x : ι → ℝ => x ∘ e) P)
    (hK : ∀ z ∈ polyhedron K, ∃ x ∈ P, x ∘ e = z) :
    Divides K (X.image fun G => G.image fun x => x ∘ e) where
  isLowerSet := by
    intro F F' hF hFX
    obtain ⟨G, hG, rfl⟩ := mem_image.1 (mem_coe.1 hFX)
    obtain ⟨G', hG', rfl⟩ := subset_image_iff.1 hF
    exact mem_coe.2 (mem_image_of_mem _ (hX.isLowerSet hG' hG))
  injOn := by
    -- the weights of the points with these coordinates
    have key : ∀ u ∈ weights (∑ F ∈ X.image fun G => G.image fun x => x ∘ e, simplex F),
        ∃ u' ∈ weights (∑ F ∈ X, simplex F), point u' ∈ P ∧ point u' ∘ e = point u ∧
          (∀ g ∈ P, u' g = u (g ∘ e)) ∧ ∀ z, u z ≠ 0 → ∃ g ∈ P, g ∘ e = z := by
      rintro u ⟨h₀, h₁, F, hF, hu⟩
      obtain ⟨G, hG, rfl⟩ := mem_image.1 (mem_support_sum_simplex.1 hF)
      have hGP := hX.mem G hG
      have hinj : Set.InjOn (fun x : ι → ℝ => x ∘ e) G := he.mono hGP
      have h₁' : ∑ g ∈ G, u (g ∘ e) = 1 := by
        rw [← h₁, mass_eq_sum hu, sum_image hinj]
      obtain ⟨x, hx, hGx⟩ := hX.exists_cell G hG
      refine ⟨weigh G fun g => u (g ∘ e), weigh_mem_weights (mem_support_sum_simplex.2 hG)
        (fun _ _ => h₀ _) h₁', ?_, ?_, fun g hg => ?_, fun z hz => ?_⟩
      · rw [point_weigh]
        exact h.point_weigh_mem hx (fun g hg => ⟨hGP g hg, hGx g hg⟩) (fun _ _ => h₀ _) h₁'
      · rw [point_weigh, point_eq_sum hu, sum_image hinj]
        ext v
        simp [Finset.sum_apply]
      · by_cases hgG : g ∈ G
        · exact weigh_apply_of_mem _ hgG
        · rw [weigh_apply_of_notMem _ hgG]
          by_contra hne
          obtain ⟨g', hg', hgg'⟩ := mem_image.1 (hu (Finsupp.mem_support_iff.2 (Ne.symm hne)))
          exact hgG (he (hGP g' hg') hg hgg' ▸ hg')
      · obtain ⟨g, hg, hgz⟩ := mem_image.1 (hu (Finsupp.mem_support_iff.2 hz))
        exact ⟨g, hGP g hg, hgz⟩
    intro u hu v hv huv
    obtain ⟨u', hu', hPu, hpu, huu', hur⟩ := key u hu
    obtain ⟨v', hv', hPv, hpv, hvv', hvr⟩ := key v hv
    obtain rfl := hX.injOn hu' hv' (he hPu hPv (hpu.trans (huv.trans hpv.symm)))
    ext z
    by_cases hz : ∃ g ∈ P, g ∘ e = z
    · obtain ⟨g, hg, rfl⟩ := hz
      rw [← huu' g hg, hvv' g hg]
    · rw [not_not.1 (mt (hur z) hz), not_not.1 (mt (hvr z) hz)]
  exists_mem := by
    intro c hc z hz
    obtain ⟨x, hx, rfl⟩ := hK z (Set.mem_biUnion hc hz)
    obtain ⟨G, hG, hGx, hxG⟩ := hX.exists_mem x hx
    refine ⟨G.image fun x => x ∘ e, mem_image_of_mem _ hG, fun y hy => ?_, ?_⟩
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 (mem_coe.1 hy)
      obtain ⟨c', -, h₀, h₁, -⟩ := Set.mem_iUnion₂.1 (hP g (hX.mem G hG g hg))
      exact ⟨h₀, h₁, fun v hv => not_not.1 fun h => hGx g hg h (hz.2.2 v hv)⟩
    · have := LinearMap.image_convexHull (LinearMap.funLeft ℝ ℝ e) (G : Set (ι → ℝ))
      rw [coe_image]
      exact this.subset (Set.mem_image_of_mem _ hxG)

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T T' : Chain E} {n : V → E}
  {k : ℕ}

/-- The points of two complexes as pairs of barycentric coordinates. -/
def pairs (n : V → E) (T T' : Chain E) : Set (V ⊕ V → ℝ) :=
  {x | x ∘ Sum.inl ∈ polyhedron (numberedFaces n T) ∧
    x ∘ Sum.inr ∈ polyhedron (numberedFaces n T') ∧
      Fintype.linearCombination ℝ n (x ∘ Sum.inl) = Fintype.linearCombination ℝ n (x ∘ Sum.inr)}

/-- The simplices of two complexes cut each other into polyhedra. -/
theorem exists_isPolyhedral_pairs (n : V → E) (T T' : Chain E) :
    ∃ f : (V ⊕ V → ℝ) →ₗ[ℝ] ℝ × ℝ × E, IsPolyhedral f (pairs n T T') := by
  let l : (V ⊕ V → ℝ) →ₗ[ℝ] V → ℝ := LinearMap.funLeft ℝ ℝ Sum.inl
  let r : (V ⊕ V → ℝ) →ₗ[ℝ] V → ℝ := LinearMap.funLeft ℝ ℝ Sum.inr
  let σ : (V → ℝ) →ₗ[ℝ] ℝ := ∑ v, LinearMap.proj v
  have hσ (x : V → ℝ) : σ x = ∑ v, x v := LinearMap.sum_apply _ _ _
  let f := (σ ∘ₗ l).prod ((σ ∘ₗ r).prod
    (Fintype.linearCombination ℝ n ∘ₗ l - Fintype.linearCombination ℝ n ∘ₗ r))
  have hf (x : V ⊕ V → ℝ) : f x = (∑ v, x (.inl v), ∑ v, x (.inr v),
      Fintype.linearCombination ℝ n (x ∘ Sum.inl) - Fintype.linearCombination ℝ n (x ∘ Sum.inr)) :=
    congrArg₂ Prod.mk (hσ (x ∘ Sum.inl)) (congrArg₂ Prod.mk (hσ (x ∘ Sum.inr)) rfl)
  have hfx {x : V ⊕ V → ℝ} (hx : x ∈ pairs n T T') : f x = (1, 1, 0) := by
    obtain ⟨h₁, h₂, h₃⟩ := hx
    obtain ⟨-, -, -, h₁, -⟩ := Set.mem_iUnion₂.1 h₁
    obtain ⟨-, -, -, h₂, -⟩ := Set.mem_iUnion₂.1 h₂
    rw [hf, h₃, sub_self]
    exact congrArg₂ _ h₁ (congrArg₂ _ h₂ rfl)
  refine ⟨f, fun x hx i => ?_, fun x hx y hy => (hfx hx).trans (hfx hy).symm,
    fun x hx y h₀ hxy hs => ?_, fun d hd h₀ => ?_, fun h => ?_⟩
  · obtain ⟨-, -, h₁, -⟩ := Set.mem_iUnion₂.1 hx.1
    obtain ⟨-, -, h₂, -⟩ := Set.mem_iUnion₂.1 hx.2.1
    exact i.casesOn h₁ h₂
  · have h₁ := (hf y).symm.trans (hxy.trans (hfx hx))
    simp only [Prod.mk.injEq] at h₁
    obtain ⟨c, hc, -, -, hxc⟩ := Set.mem_iUnion₂.1 hx.1
    obtain ⟨c', hc', -, -, hxc'⟩ := Set.mem_iUnion₂.1 hx.2.1
    exact ⟨Set.mem_biUnion hc ⟨fun v => h₀ _, h₁.1, fun v hv => not_not.1 fun h => hs h (hxc v hv)⟩,
      Set.mem_biUnion hc' ⟨fun v => h₀ _, h₁.2.1, fun v hv => not_not.1 fun h => hs h (hxc' v hv)⟩,
      sub_eq_zero.1 h₁.2.2⟩
  · have h₁ := (hf d).symm.trans hd
    simp only [Prod.mk_eq_zero] at h₁
    funext i
    rcases i with v | v
    · exact (sum_eq_zero_iff_of_nonneg fun v _ => h₀ (.inl v)).1 h₁.1 v (mem_univ v)
    · exact (sum_eq_zero_iff_of_nonneg fun v _ => h₀ (.inr v)).1 h₁.2.1 v (mem_univ v)
  · exact zero_ne_one (congrArg Prod.fst ((map_zero f).symm.trans (hfx h)))

end

section

variable [DecidableEq V] {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : Chain E}
  {n : V → E} {k : ℕ}

open Classical in
/-- The simplices that divide a polyhedral complex are joined to a complex in which some coordinates
are barycentric, when they do not divide the boundary. -/
theorem DividesCells.stellar (h : IsPolyhedral f P) {X : Finset (Finset (ι → ℝ))}
    (hX : DividesCells P X) (hn : Function.Injective n)
    (hr : ∀ F ∈ T.support, (F : Set E) ⊆ Set.range n) (hT : ∀ F ∈ T.support, F.card = k + 1)
    (hT₀ : T ≠ 0) (hfull : HasFullBoundary T) (hi : Set.InjOn point (weights T)) {e : V → ι}
    (hP : ∀ x ∈ P, x ∘ e ∈ polyhedron (numberedFaces n T))
    (he : Set.InjOn (fun x : ι → ℝ => x ∘ e) P)
    (hK : ∀ z ∈ polyhedron (numberedFaces n T), ∃ x ∈ P, x ∘ e = z) (h₀ : ∅ ∈ X)
    (hB : ∀ c ∈ numberedFaces n (bd T), ∃ G ∈ X, G.image (fun x => x ∘ e) = corners c) :
    Stellar ∅ T (∑ G ∈ X with G.card = k + 1,
      simplex (G.image fun x => Fintype.linearCombination ℝ n (x ∘ e))) := by
  have key := stellar_of_divides hn hr hT hT₀ hfull hi (hX.divides h hP he hK) (fun F hF => ?_)
    (mem_image.2 ⟨∅, h₀, image_empty _⟩) fun c hc => mem_image.2 (hB c hc)
  · convert key using 1
    have hinj : Set.InjOn (fun G : Finset (ι → ℝ) => G.image fun x => x ∘ e) X :=
      fun G hG G' hG' hGG' => coe_injective <| he.image (hX.mem G hG) (hX.mem G' hG') <| by
        simpa using congrArg ((↑) : Finset (V → ℝ) → Set (V → ℝ)) hGG'
    rw [filter_image, sum_image (hinj.mono (filter_subset _ _))]
    refine sum_congr (filter_congr fun G hG => ?_) fun G _ => ?_
    · rw [card_image_of_injOn (he.mono (hX.mem G hG))]
    · rw [image_image]
      rfl
  · obtain ⟨G, hG, rfl⟩ := mem_image.1 hF
    obtain ⟨x, hx, hGx⟩ := hX.exists_cell G hG
    obtain ⟨c, hc, -, -, hxc⟩ := Set.mem_iUnion₂.1 (hP x hx)
    refine ⟨c, hc, fun y hy => ?_⟩
    obtain ⟨g, hg, rfl⟩ := mem_image.1 (mem_coe.1 hy)
    obtain ⟨-, -, h₀, h₁, -⟩ := Set.mem_iUnion₂.1 (hP g (hX.mem G hG g hg))
    exact ⟨h₀, h₁, fun v hv => not_not.1 fun h => hGx g hg h (hxc v hv)⟩

end

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T T' : Chain E} {k : ℕ}

/-- **Complexes with the same full boundary** that cover the same set are joined by starrings. -/
theorem stellar_of_bd_eq (hT : ∀ F ∈ T.support, F.card = k + 1)
    (hT' : ∀ F ∈ T'.support, F.card = k + 1) (hi : Set.InjOn point (weights T))
    (hi' : Set.InjOn point (weights T')) (hfull : HasFullBoundary T) (hfull' : HasFullBoundary T')
    (hbd : bd T = bd T') (h : point '' weights T = point '' weights T') : Stellar ∅ T T' := by
  classical
  have hne {T : Chain E} (hT : ∀ F ∈ T.support, F.card = k + 1) (hT₀ : T ≠ 0) :
      (point '' weights T).Nonempty := by
    obtain ⟨F, hF⟩ := Finsupp.support_nonempty_iff.2 hT₀
    obtain ⟨v, hv⟩ := card_pos.1 ((Nat.succ_pos k).trans_eq (hT F hF).symm)
    exact ⟨v, mem_image_weights hF hv⟩
  have hzero : point '' weights (0 : Chain E) = ∅ := by simp [weights]
  obtain rfl | hT₀ := eq_or_ne T 0
  · obtain rfl : T' = 0 := by_contra fun h' => (hne hT' h').ne_empty (h.symm.trans hzero)
    exact .refl _
  have hT₀' : T' ≠ 0 := by
    rintro rfl
    exact (hne hT hT₀).ne_empty (h.trans hzero)
  let Q := (T.support ∪ T'.support).biUnion id
  let n : Q → E := Subtype.val
  have hn : Function.Injective n := Subtype.val_injective
  have hr {F : Finset E} (hF : F ∈ T.support ∪ T'.support) : (F : Set E) ⊆ Set.range n :=
    fun v hv => ⟨⟨v, mem_biUnion.2 ⟨F, hF, hv⟩⟩, rfl⟩
  have hrT : ∀ F ∈ T.support, (F : Set E) ⊆ Set.range n := fun F hF => hr (mem_union_left _ hF)
  have hrT' : ∀ F ∈ T'.support, (F : Set E) ⊆ Set.range n := fun F hF => hr (mem_union_right _ hF)
  obtain ⟨f, hf⟩ := exists_isPolyhedral_pairs n T T'
  obtain ⟨X, hX, hsimp⟩ := hf.exists_dividesCells
  let π := Fintype.linearCombination ℝ n
  have hext {x y : Q ⊕ Q → ℝ} (h₁ : x ∘ Sum.inl = y ∘ Sum.inl) (h₂ : x ∘ Sum.inr = y ∘ Sum.inr) :
      x = y := funext fun i => i.casesOn (congrFun h₁) (congrFun h₂)
  have hl : Set.InjOn (fun x : Q ⊕ Q → ℝ => x ∘ Sum.inl) (pairs n T T') := fun x hx y hy hxy =>
    hext hxy (injOn_numberedFaces hi' hn hx.2.1 hy.2.1
      (hx.2.2.symm.trans ((congrArg π hxy).trans hy.2.2)))
  have hr : Set.InjOn (fun x : Q ⊕ Q → ℝ => x ∘ Sum.inr) (pairs n T T') := fun x hx y hy hxy =>
    hext (injOn_numberedFaces hi hn hx.1 hy.1
      (hx.2.2.trans ((congrArg π hxy).trans hy.2.2.symm))) hxy
  have hK : ∀ z ∈ polyhedron (numberedFaces n T), ∃ x ∈ pairs n T T', x ∘ Sum.inl = z := by
    intro z hz
    obtain ⟨y, hy, hyz, -⟩ := exists_mem_weights hn hz
    obtain ⟨z', hz', hzz'⟩ := exists_mem_numberedFaces hn hrT' (h ▸ Set.mem_image_of_mem point hy)
    exact ⟨Sum.elim z z', ⟨hz, hz', hyz.symm.trans hzz'.symm⟩, rfl⟩
  have hK' : ∀ z ∈ polyhedron (numberedFaces n T'), ∃ x ∈ pairs n T T', x ∘ Sum.inr = z := by
    intro z hz
    obtain ⟨y, hy, hyz, -⟩ := exists_mem_weights hn hz
    obtain ⟨z', hz', hzz'⟩ := exists_mem_numberedFaces hn hrT (h ▸ Set.mem_image_of_mem point hy)
    exact ⟨Sum.elim z' z, ⟨hz', hz, hzz'.trans hyz⟩, rfl⟩
  have h₀ : ∅ ∈ X := by
    obtain ⟨v, hv⟩ := hne hT hT₀
    obtain ⟨z, hz, -⟩ := exists_mem_numberedFaces hn hrT hv
    obtain ⟨x, hx, -⟩ := hK z hz
    obtain ⟨G, hG, -⟩ := hX.exists_mem x hx
    exact hX.isLowerSet (empty_subset G) hG
  have hB : ∀ c ∈ numberedFaces n (bd T),
      c.image (fun v => Sum.elim (Pi.single v 1) (Pi.single v 1)) ∈ X := by
    intro c hc
    obtain rfl | hne := c.eq_empty_or_nonempty
    · simpa using h₀
    have hcT := (isRelative_numberedFaces hn hrT hT hT₀ hfull).subset (mem_insert_of_mem hc)
    have hcT' := (isRelative_numberedFaces hn hrT' hT' hT₀' hfull').subset
      (mem_insert_of_mem (hbd ▸ hc))
    have hdiag : ∀ z ∈ closedFace c, Sum.elim z z ∈ pairs n T T' := fun z hz =>
      ⟨Set.mem_biUnion hcT hz, Set.mem_biUnion hcT' hz, rfl⟩
    have hc₀ : 0 < (c.card : ℝ) := by exact_mod_cast hne.card_pos
    have hsupp {v : Q} {i : Q ⊕ Q}
        (h : Sum.elim (Pi.single v (1 : ℝ)) (Pi.single v 1) i ≠ 0) : i.elim id id = v := by
      rcases i with w | w <;> exact by_contra fun hne => h (Pi.single_eq_of_ne hne 1)
    refine hsimp _ (fun g hg => ?_) ⟨_, hdiag (fun v => if v ∈ c then (c.card : ℝ)⁻¹ else 0)
      ⟨fun v => ?_, ?_, fun v hv => if_neg hv⟩, fun g hg i hi => ?_⟩ fun g hg u hu hug hgu => ?_
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
      exact hdiag _ ((isSubdivision_corners {c}).subset c (mem_singleton_self c) (corners c)
        (by simp) (mem_image_of_mem _ hv))
    · dsimp only
      split_ifs <;> positivity
    · simp [hc₀.ne', -univ_eq_attach]
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
      obtain rfl := hsupp hi
      rcases i with w | w <;> exact (if_pos hv).trans_ne (inv_ne_zero hc₀.ne')
    · have huc (i : Q ⊕ Q) (hi : u i ≠ 0) : i.elim id id ∈ c := by
        obtain ⟨g, hg, hgi⟩ := Set.mem_iUnion₂.1 (hug hi)
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
        exact (hsupp hgi).symm ▸ hv
      obtain ⟨-, -, h₀, h₁, -⟩ := Set.mem_iUnion₂.1 hu.2.1
      have huu : u ∘ Sum.inl = u ∘ Sum.inr := injOn_numberedFaces hi hn hu.1 (Set.mem_biUnion hcT
        ⟨h₀, h₁, fun v hv => not_not.1 fun h => hv (huc (.inr v) h)⟩) hu.2.2
      have hui (i : Q ⊕ Q) : u i = u (.inl (i.elim id id)) := by
        rcases i with w | w
        exacts [rfl, (congrFun huu w).symm]
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hg
      obtain ⟨i, hgi, hi⟩ := hgu
      intro j hj
      rw [mem_support, hui, hsupp hj, ← hsupp hgi, ← hui]
      exact hi
  have h₁ := hX.stellar hf hn hrT hT hT₀ hfull hi (fun x hx => hx.1) hl hK h₀ fun c hc =>
    ⟨_, hB c hc, by rw [image_image]; rfl⟩
  have h₂ := hX.stellar hf hn hrT' hT' hT₀' hfull' hi' (fun x hx => hx.2.1) hr hK' h₀ fun c hc =>
    ⟨_, hB c (hbd ▸ hc), by rw [image_image]; rfl⟩
  have h₁₂ : ∑ G ∈ X with G.card = k + 1, simplex (G.image fun x => π (x ∘ Sum.inl)) =
      ∑ G ∈ X with G.card = k + 1, simplex (G.image fun x => π (x ∘ Sum.inr)) :=
    sum_congr rfl fun G hG => congrArg simplex <| image_congr fun x hx =>
      (hX.mem G (mem_filter.1 hG).1 x hx).2.2
  exact (h₁₂ ▸ h₁).trans _ _ _ h₂.symm

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {T T' : Chain E}

/-- **The relative linear theorem of Pachner.** Embedded complexes with the same boundary that cover
the same set are joined by linear moves. -/
theorem moves_of_bd_eq (hT : IsEmbedded T) (hT' : IsEmbedded T') (hbd : bd T = bd T')
    (h : point '' weights T = point '' weights T') : Moves ∅ T T' := by
  obtain ⟨S, hS, hf, hm, hc⟩ := hT.exists_hasFullBoundary
  obtain ⟨S', hS', hf', hm', hc'⟩ := hT'.exists_hasFullBoundary
  exact (hm.trans ((stellar_of_bd_eq hS.card_eq hS'.card_eq hS.injOn hS'.injOn hf hf'
    (hm.bd_eq.trans (hbd.trans hm'.bd_eq.symm)) (hc.trans (h.trans hc'.symm))).moves hS)).trans
    hm'.symm

end

end DefectTQFT.Linear
