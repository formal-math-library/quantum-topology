/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.VertexGauge
import Canon.Lemmas.HQFT.StateSum.Relative.Collared
import Canon.Lemmas.HQFT.StateSum.Relative.Moves
import Canon.Lemmas.SimplicialComplex.CollaredCompletion
import Canon.Lemmas.SimplicialComplex.PLHomeomorphic

/-!
# The sum of a completed cone cylinder over two marks

The top of a cone cylinder over the union of two marks has carriers in a base and a vertex of
the base for every vertex; degrees on the base, changed by a gauge of the top, give degrees on
the cylinder.  The normalised sum on the completion, read on numbers by a code that keeps the
order of the bottom, is kept by starrings of the top and by renamings of it.

## Main definitions

* `HQFT.StateSum.liftDeg`: the degrees on a cone cylinder.
* `HQFT.StateSum.completedSum`: the normalised sum.

## Main results

* `HQFT.StateSum.completedSum_stellar`: starring an edge of the top.
* `HQFT.StateSum.completedSum_map`: renaming the top, with another base, code and gauge.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open PreAbstractSimplicialComplex.CollarVertex
open StateSum (gaugeDeg IsFlatOn)

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

section Lift

variable {G : Type*} [Group G] {U V W₀ : Type*} [LinearOrder U]

/-- A gauge of the top as a gauge of the cone cylinder, trivial off the top. -/
def topGauge (l : V → G) : CollarVertex U V → G
  | top v => l v
  | _ => 1

/-- The degrees on a cone cylinder that degrees `h` on the base and the standing vertices `π` of
the top give, changed by the gauge `l` of the top. -/
def liftDeg (ι : U → W₀) (h : W₀ → W₀ → G) (π : V → W₀) (l : V → G) :
    CollarVertex U V → CollarVertex U V → G :=
  gaugeDeg (topGauge l) fun a b => h (project ι (mapTop π a)) (project ι (mapTop π b))

theorem liftDeg_bottom (ι : U → W₀) (h : W₀ → W₀ → G) (π : V → W₀) (l : V → G) (u v : U) :
    liftDeg ι h π l (bottom u) (bottom v) = h (ι u) (ι v) := by
  simp [liftDeg, gaugeDeg, topGauge, mapTop, project]

variable [DecidableEq U] [DecidableEq W₀] {L : PreAbstractSimplicialComplex U}

/-- A code of the vertices of a completed cone cylinder by numbers keeps the order of the bottom
and puts the bottom below the new vertex. -/
structure IsCollarCode (κ : WithTop (CollarVertex U V) → ℕ) : Prop where
  injective : Function.Injective κ
  bottom_lt : ∀ u v : U, u < v →
    κ (bottom u : CollarVertex U V) < κ (bottom v : CollarVertex U V)
  lt_top : ∀ u : U, κ (bottom u : CollarVertex U V) < κ ⊤

variable [DecidableEq V] {A : PreAbstractSimplicialComplex V} {car : V → Finset W₀}
  {ι : U → W₀} {κ : WithTop (CollarVertex U V) → ℕ}

/-- The edges of the cylinder on numbers. -/
theorem deletion_map_code (hκ : IsCollarCode κ) :
    ((collaredCompletion L A car ι).map κ).deletion (κ ⊤) =
      (collared L A car ι).map fun a => κ a := by
  rw [← deletion_map hκ.injective.injOn, deletion_collaredCompletion, map_map]
  rfl

/-- A pair of the cylinder on numbers comes from a pair of vertices that span a simplex. -/
theorem exists_pair_of_mem_deletion (hκ : IsCollarCode κ) {x y : ℕ}
    (h : ({x, y} : Finset ℕ) ∈
      (((collaredCompletion L A car ι).map κ).deletion (κ ⊤)).faces) :
    ∃ a b : CollarVertex U V, κ a = x ∧ κ b = y ∧
      ({a, b} : Finset (CollarVertex U V)) ∈ (collared L A car ι).faces := by
  rw [deletion_map_code hκ] at h
  obtain ⟨t, ht, hte⟩ := mem_faces_map.1 h
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (show x ∈ t.image _ by rw [hte]; simp)
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (show y ∈ t.image _ by rw [hte]; simp)
  exact ⟨a, b, rfl, rfl, mem_faces_of_subset ht
    (by simp [Finset.insert_subset_iff, ha, hb]) ⟨a, by simp⟩⟩

/-- A pair that spans a simplex with the new vertex lies on the bottom. -/
theorem exists_bottom_of_insert_mem (hκ : IsCollarCode κ) {s : Finset ℕ}
    (h : insert (κ ⊤) s ∈ ((collaredCompletion L A car ι).map κ).faces) {x : ℕ} (hx : x ∈ s)
    (hxq : x ≠ κ ⊤) : ∃ u : U, κ (bottom u : CollarVertex U V) = x := by
  obtain ⟨t, ht, hte⟩ := mem_faces_map.1 h
  have htop : ⊤ ∈ t := hκ.injective.mem_finset_image.1 (hte.symm ▸ Finset.mem_insert_self _ _)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (show x ∈ t.image κ by rw [hte]; simp [hx])
  obtain ⟨r, -, hr⟩ := exists_of_top_mem ht htop
  rcases Finset.mem_insert.1 (hr ha) with rfl | h'
  · exact absurd rfl hxq
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h'
    exact ⟨u, rfl⟩

/-- The degrees on a simplex of the cylinder are flat. -/
theorem isFlatOn_liftDeg {K : Set (Finset W₀)} {h : W₀ → W₀ → G}
    (hflat : ∀ M ∈ K, IsFlatOn h M) (hcar : ∀ a ∈ A.faces, ∃ M ∈ K, a.biUnion car ⊆ M)
    (hL : ∀ σ ∈ L.faces, σ.image ι ∈ K) {π : V → W₀} (hπ : ∀ v, π v ∈ car v) (l : V → G)
    {t : Finset (CollarVertex U V)} (ht : t ∈ (collared L A car ι).faces)
    {s : Set (CollarVertex U V)}
    (hs : ∀ a ∈ s, a ∈ t ∨ ∃ w u v, a = top w ∧ top u ∈ t ∧ top v ∈ t ∧
      car w = car u ∪ car v) :
    IsFlatOn (liftDeg ι h π l) s := by
  obtain ⟨M, hM, h₁, h₂, h₃⟩ := exists_face_carriers hcar hL ht
  refine IsFlatOn.gaugeDeg ((hflat M hM).comp fun a ha => ?_) _
  rcases hs a ha with hat | ⟨w, u, v, rfl, hu, hv, hw⟩
  · rcases a with v | u | σ
    · exact h₁ v hat (hπ v)
    · exact h₂ u hat
    · exact h₃ σ hat (Finset.mem_image_of_mem ι (Finset.min'_mem _ _))
  · exact (Finset.union_subset (h₁ u hu) (h₁ v hv)) (hw ▸ hπ w)

/-- The degree of a reversed edge of the cylinder is the inverse. -/
theorem liftDeg_swap {K : Set (Finset W₀)} {h : W₀ → W₀ → G}
    (hflat : ∀ M ∈ K, IsFlatOn h M) (hcar : ∀ a ∈ A.faces, ∃ M ∈ K, a.biUnion car ⊆ M)
    (hL : ∀ σ ∈ L.faces, σ.image ι ∈ K) {π : V → W₀} (hπ : ∀ v, π v ∈ car v) (l : V → G)
    {a b : CollarVertex U V} (hab : ({a, b} : Finset _) ∈ (collared L A car ι).faces) :
    liftDeg ι h π l b a = (liftDeg ι h π l a b)⁻¹ := by
  have hf := isFlatOn_liftDeg hflat hcar hL hπ l hab (s := {a, b}) fun c hc => Or.inl (by
    simpa using hc)
  have h0 : liftDeg ι h π l a a = 1 :=
    mul_eq_right.1 (hf a (by simp) a (by simp) a (by simp)).symm
  exact eq_inv_of_mul_eq_one_left (h0 ▸ (hf a (by simp) b (by simp) a (by simp)).symm)

end Lift

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {M₀ M₁ : XManifold.{u} X x 2}
  {m₀ : Mark x M₀} {m₁ : Mark x M₁} (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)

section Weights

variable {Λ Λ' : Type*} (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R)

/-- An extension read along a map of the arguments that reflects the domain. -/
theorem extend_apply_map {α β β' δ : Type*} {g : α → β} {g' : α → β'} {p : β → β'}
    (hg : Function.Injective g) (hpg : ∀ a, p (g a) = g' a)
    (hp : ∀ a z, p z = g' a → z = g a) {v : α → δ} {d : β → δ} {d' : β' → δ} {z : β} {z' : β'}
    (hz' : p z = z') (hd : d' z' = d z) :
    Function.extend g' v d' z' = Function.extend g v d z := by
  subst hz'
  by_cases hz : ∃ a, g a = z
  · obtain ⟨a, rfl⟩ := hz
    rw [hg.extend_apply, hpg]
    refine Function.Injective.extend_apply (fun b c h => hg ?_) _ _ a
    exact hp c (g b) ((hpg b).trans h)
  · rw [Function.extend_apply' _ _ _ hz, Function.extend_apply', hd]
    exact fun ⟨a, ha⟩ => hz ⟨a, (hp a z ha.symm).symm⟩

/-- A map of the top does not change the weights of the labels. -/
theorem collaredEdgeWeight_mapTop (e : Λ → Λ') (a b : CollarVertex (BaseVertex m₀ m₁) Λ) (g : G) :
    collaredEdgeWeight m₀ m₁ φ R c₀ c₁ (mapTop e a) (mapTop e b) g =
      collaredEdgeWeight m₀ m₁ φ R c₀ c₁ a b g := by
  unfold collaredEdgeWeight
  let pe : CollarVertex (BaseVertex m₀ m₁) Λ → CollarVertex (BaseVertex m₀ m₁) Λ' := mapTop e
  let p := Prod.map pe pe
  refine extend_apply_map (p := p) (z := (a, b)) ?inj₀ ?pg₀ ?ref₀ ?eq₀
    (extend_apply_map (p := p) (z := (a, b)) ?inj₁ ?pg₁ ?ref₁ ?eq₁ ?def₁)
  all_goals first | rfl | exact fun _ => rfl | skip
  all_goals
    intro t t' h
    first
    | exact Subtype.ext (by simpa [Prod.ext_iff] using h)
    | simpa [p, pe, Prod.ext_iff, mapTop_eq_bottom] using h

/-- A map of the top does not change the weights of the states. -/
theorem collaredTriangleWeight_mapTop (e : Λ → Λ')
    (a b c : CollarVertex (BaseVertex m₀ m₁) Λ) :
    collaredTriangleWeight m₀ m₁ φ R c₀ c₁ (mapTop e a) (mapTop e b) (mapTop e c) =
      collaredTriangleWeight m₀ m₁ φ R c₀ c₁ a b c := by
  unfold collaredTriangleWeight
  let pe : CollarVertex (BaseVertex m₀ m₁) Λ → CollarVertex (BaseVertex m₀ m₁) Λ' := mapTop e
  let p := Prod.map pe (Prod.map pe pe)
  refine extend_apply_map (p := p) (z := (a, b, c)) ?inj₀ ?pg₀ ?ref₀ ?eq₀
    (extend_apply_map (p := p) (z := (a, b, c)) ?inj₁ ?pg₁ ?ref₁ ?eq₁ ?def₁)
  all_goals first | rfl | exact fun _ => rfl | skip
  all_goals
    intro t t' h
    first
    | exact Subtype.ext (by simpa [Prod.ext_iff] using h)
    | simpa [p, pe, Prod.ext_iff, mapTop_eq_bottom] using h

open Classical in
/-- Off the simplices of the bottom the labels have the weights of their degree. -/
theorem collaredEdgeWeight_of_notMem {a b : CollarVertex (BaseVertex m₀ m₁) Λ} (g : G)
    (h : ∀ u v, a = bottom u → b = bottom v → ({u, v} : Finset _) ∉ (baseUnion m₀ m₁).faces) :
    collaredEdgeWeight m₀ m₁ φ R c₀ c₁ a b g = fun j => if j.1 = g then R.weight j else 0 := by
  unfold collaredEdgeWeight
  rw [Function.extend_apply', Function.extend_apply']
  · rintro ⟨e, he⟩
    simp only [Prod.mk.injEq] at he
    exact h _ _ he.1.symm he.2.symm (Or.inr ⟨_, e.2.2, by simp [Finset.image_insert]⟩)
  · rintro ⟨e, he⟩
    simp only [Prod.mk.injEq] at he
    exact h _ _ he.1.symm he.2.symm (Or.inl ⟨_, e.2.2, by simp [Finset.image_insert]⟩)

/-- Only labels of the degree of a pair have weights, if on the bottom it is that of the mark. -/
theorem fst_eq_of_collaredEdgeWeight_ne_zero {a b : CollarVertex (BaseVertex m₀ m₁) Λ} {g : G}
    (h₀ : ∀ u v, u < v → ({u, v} : Finset _) ∈ m₀.T.faces →
      a = bottom (toLex (Sum.inl u)) → b = bottom (toLex (Sum.inl v)) → g = m₀.deg φ u v)
    (h₁ : ∀ u v, u < v → ({u, v} : Finset _) ∈ m₁.T.faces →
      a = bottom (toLex (Sum.inr u)) → b = bottom (toLex (Sum.inr v)) → g = m₁.deg φ u v)
    {j : R.Label} (hj : collaredEdgeWeight m₀ m₁ φ R c₀ c₁ a b g j ≠ 0) : j.1 = g := by
  classical
  unfold collaredEdgeWeight at hj
  rw [Function.extend_def] at hj
  split_ifs at hj with h'
  · have he := Prod.ext_iff.1 h'.choose_spec
    by_cases hl : j = m₀.label φ R c₀.1 h'.choose
    · rw [h₀ _ _ h'.choose.2.1 h'.choose.2.2 he.1.symm he.2.symm, hl]
      rfl
    · exact absurd (if_neg hl) hj
  · rw [Function.extend_def] at hj
    split_ifs at hj with h''
    · have he := Prod.ext_iff.1 h''.choose_spec
      by_cases hl : j = m₁.label φ R c₁.1 h''.choose
      · rw [h₁ _ _ h''.choose.2.1 h''.choose.2.2 he.1.symm he.2.symm, hl]
        rfl
      · exact absurd (if_neg hl) hj
    · by_contra hg
      exact hj (if_neg hg)

/-- Off the triangles of the bottom the states have weight one. -/
theorem collaredTriangleWeight_of_notMem {a b c : CollarVertex (BaseVertex m₀ m₁) Λ}
    (h : ∀ u v z, a = bottom u → b = bottom v → c = bottom z →
      ({u, v, z} : Finset _) ∉ (baseUnion m₀ m₁).faces) :
    collaredTriangleWeight m₀ m₁ φ R c₀ c₁ a b c = fun _ => 1 := by
  classical
  unfold collaredTriangleWeight
  rw [Function.extend_apply', Function.extend_apply']
  · rintro ⟨e, he⟩
    simp only [Prod.mk.injEq] at he
    exact h _ _ _ he.1.symm he.2.1.symm he.2.2.symm
      (Or.inr ⟨_, e.2.2.2, by simp [Finset.image_insert]⟩)
  · rintro ⟨e, he⟩
    simp only [Prod.mk.injEq] at he
    exact h _ _ _ he.1.symm he.2.1.symm he.2.2.symm
      (Or.inl ⟨_, e.2.2.2, by simp [Finset.image_insert]⟩)

end Weights

/-- Degrees on the base of a cone cylinder over two marks: they are flat on a family `K` that
contains the two marks, and on these they are the degrees of the marks. -/
structure HasBaseDegrees {W₀ : Type*} [DecidableEq W₀] (ι : BaseVertex m₀ m₁ → W₀)
    (K : Set (Finset W₀)) (h : W₀ → W₀ → G) : Prop where
  flat : ∀ M ∈ K, IsFlatOn h M
  mem : ∀ σ ∈ (baseUnion m₀ m₁).faces, σ.image ι ∈ K
  deg₀ : ∀ u v, u < v → ({u, v} : Finset _) ∈ m₀.T.faces →
    h (ι (toLex (Sum.inl u))) (ι (toLex (Sum.inl v))) = m₀.deg φ u v
  deg₁ : ∀ u v, u < v → ({u, v} : Finset _) ∈ m₁.T.faces →
    h (ι (toLex (Sum.inr u))) (ι (toLex (Sum.inr v))) = m₁.deg φ u v

section Sum

variable {W₀ : Type*} [DecidableEq W₀] {V : Type*} [DecidableEq V]
  (ι : BaseVertex m₀ m₁ → W₀) (h : W₀ → W₀ → G) (π : V → W₀) (car : V → Finset W₀)
  (κ : WithTop (CollarVertex (BaseVertex m₀ m₁) V) → ℕ)

/-- The degrees of a completed cone cylinder read on numbers, one outside the cylinder. -/
def codeDeg (l : V → G) (p q : ℕ) : G :=
  Function.extend
    (fun ab : CollarVertex (BaseVertex m₀ m₁) V × CollarVertex (BaseVertex m₀ m₁) V =>
      (κ ab.1, κ ab.2))
    (fun ab => liftDeg ι h π l ab.1 ab.2) (fun _ => 1) (p, q)

/-- The weights of the labels of a completed cone cylinder read on numbers. -/
def codeWeight (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (l : V → G) (p q : ℕ) : R.Label → k :=
  Function.extend
    (fun ab : CollarVertex (BaseVertex m₀ m₁) V × CollarVertex (BaseVertex m₀ m₁) V =>
      (κ ab.1, κ ab.2))
    (fun ab => collaredEdgeWeight m₀ m₁ φ R c₀ c₁ ab.1 ab.2 (liftDeg ι h π l ab.1 ab.2))
    (fun _ => 0) (p, q)

/-- The weights of the states of a completed cone cylinder read on numbers. -/
def codeTriangleWeight (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (p q r : ℕ) : ℕ → k :=
  Function.extend
    (fun abc : CollarVertex (BaseVertex m₀ m₁) V × CollarVertex (BaseVertex m₀ m₁) V ×
      CollarVertex (BaseVertex m₀ m₁) V => (κ abc.1, κ abc.2.1, κ abc.2.2))
    (fun abc => collaredTriangleWeight m₀ m₁ φ R c₀ c₁ abc.1 abc.2.1 abc.2.2) (fun _ _ => 1)
    (p, q, r)

/-- The normalised sum on the completion of the cone cylinder below `A`, for the code `κ`, the
gauge `l` of the top and the orderings `P`. -/
def completedSum (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (A : PreAbstractSimplicialComplex V)
    (l : V → G) (P : Set (Fin 4 → WithTop (CollarVertex (BaseVertex m₀ m₁) V))) : k :=
  (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^
      (collaredCompletion (baseUnion m₀ m₁) A car ι).vertices.ncard *
    _root_.StateSum.positionalSum R.gp R.gn ∅ (codeWeight φ R ι h π κ c₀ c₁ l)
      (codeTriangleWeight φ R κ c₀ c₁)
      (((collaredCompletion (baseUnion m₀ m₁) A car ι).map κ).deletion (κ ⊤)) ((κ ∘ ·) '' P)

variable {ι h π car κ} (hκ : IsCollarCode κ)
include hκ

omit [DecidableEq W₀] [DecidableEq V] in
theorem code_pair_injective : Function.Injective
    (fun ab : CollarVertex (BaseVertex m₀ m₁) V × CollarVertex (BaseVertex m₀ m₁) V =>
      (κ ab.1, κ ab.2)) :=
  fun a b hab => by
    simp only [Prod.mk.injEq, hκ.injective.eq_iff, WithTop.coe_inj] at hab
    exact Prod.ext hab.1 hab.2

omit [DecidableEq W₀] [DecidableEq V] in
theorem code_triple_injective : Function.Injective
    (fun abc : CollarVertex (BaseVertex m₀ m₁) V × CollarVertex (BaseVertex m₀ m₁) V ×
      CollarVertex (BaseVertex m₀ m₁) V => (κ abc.1, κ abc.2.1, κ abc.2.2)) :=
  fun a b hab => by
    simp only [Prod.mk.injEq, hκ.injective.eq_iff, WithTop.coe_inj] at hab
    exact Prod.ext hab.1 (Prod.ext hab.2.1 hab.2.2)

omit [DecidableEq W₀] [DecidableEq V] in
theorem codeDeg_apply (l : V → G) (a b : CollarVertex (BaseVertex m₀ m₁) V) :
    codeDeg ι h π κ l (κ a) (κ b) = liftDeg ι h π l a b :=
  (code_pair_injective hκ).extend_apply _ _ (a, b)

omit [DecidableEq W₀] [DecidableEq V] in
theorem codeWeight_apply (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (l : V → G)
    (a b : CollarVertex (BaseVertex m₀ m₁) V) :
    codeWeight φ R ι h π κ c₀ c₁ l (κ a) (κ b) =
      collaredEdgeWeight m₀ m₁ φ R c₀ c₁ a b (liftDeg ι h π l a b) :=
  (code_pair_injective hκ).extend_apply _ _ (a, b)

omit [DecidableEq W₀] [DecidableEq V] in
theorem codeTriangleWeight_apply (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R)
    (a b c : CollarVertex (BaseVertex m₀ m₁) V) :
    codeTriangleWeight φ R κ c₀ c₁ (κ a) (κ b) (κ c) =
      collaredTriangleWeight m₀ m₁ φ R c₀ c₁ a b c :=
  (code_triple_injective hκ).extend_apply _ _ (a, b, c)

omit [DecidableEq V] in
/-- The weights of the labels are supported in the degrees. -/
theorem fst_eq_of_codeWeight_ne_zero {K : Set (Finset W₀)} (hh : HasBaseDegrees φ ι K h)
    (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (l : V → G) {p q : ℕ} {j : R.Label}
    (hj : codeWeight φ R ι h π κ c₀ c₁ l p q j ≠ 0) : j.1 = codeDeg ι h π κ l p q := by
  classical
  by_cases hex : ∃ ab : CollarVertex (BaseVertex m₀ m₁) V × CollarVertex (BaseVertex m₀ m₁) V,
      (κ ab.1, κ ab.2) = (p, q)
  · obtain ⟨⟨a, b⟩, hab⟩ := hex
    simp only [Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    rw [codeWeight_apply φ R hκ] at hj
    rw [codeDeg_apply hκ]
    refine fst_eq_of_collaredEdgeWeight_ne_zero φ R c₀ c₁ (fun u v huv hm ha hb => ?_)
      (fun u v huv hm ha hb => ?_) hj <;> subst ha <;> subst hb <;> rw [liftDeg_bottom]
    exacts [hh.deg₀ u v huv hm, hh.deg₁ u v huv hm]
  · rw [codeWeight, Function.extend_apply' _ _ _ hex] at hj
    exact absurd rfl hj

/-- Off the triangles joined to the new vertex the states have weight one. -/
theorem codeTriangleWeight_eq_one (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R)
    {A : PreAbstractSimplicialComplex V} {p q r : ℕ}
    (hne : insert (κ ⊤) ({p, q, r} : Finset ℕ) ∉
      ((collaredCompletion (baseUnion m₀ m₁) A car ι).map κ).faces) :
    codeTriangleWeight φ R κ c₀ c₁ p q r = fun _ => 1 := by
  classical
  by_cases hex : ∃ abc : CollarVertex (BaseVertex m₀ m₁) V ×
      CollarVertex (BaseVertex m₀ m₁) V × CollarVertex (BaseVertex m₀ m₁) V,
      (κ abc.1, κ abc.2.1, κ abc.2.2) = (p, q, r)
  · obtain ⟨⟨a, b, c⟩, habc⟩ := hex
    simp only [Prod.mk.injEq] at habc
    obtain ⟨rfl, rfl, rfl⟩ := habc
    rw [codeTriangleWeight_apply φ R hκ]
    refine collaredTriangleWeight_of_notMem φ R c₀ c₁ fun u v z ha hb hc hm => hne ?_
    subst ha hb hc
    exact ⟨_, insert_top_mem hm, by simp [Finset.image_insert]⟩
  · exact Function.extend_apply' _ _ _ hex

variable {A : PreAbstractSimplicialComplex V}

open Classical in
/-- Off the pairs joined to the new vertex the labels have the weights of the degrees. -/
theorem codeWeight_eq_ite (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (l : V → G)
    {a b : CollarVertex (BaseVertex m₀ m₁) V}
    (hne : ({κ ⊤, κ a, κ b} : Finset ℕ) ∉
      ((collaredCompletion (baseUnion m₀ m₁) A car ι).map κ).faces) (j : R.Label) :
    codeWeight φ R ι h π κ c₀ c₁ l (κ a) (κ b) j =
      if j.1 = codeDeg ι h π κ l (κ a) (κ b) then R.weight j else 0 := by
  rw [codeWeight_apply φ R hκ, codeDeg_apply hκ, collaredEdgeWeight_of_notMem]
  intro u v ha hb hm
  subst ha hb
  exact hne ⟨_, insert_top_mem hm, by simp [Finset.image_insert]⟩

/-- **Starring an edge of the top keeps the normalised sum.** -/
theorem completedSum_stellar (hγ : γ.IsGFusion k)
    (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {K : Set (Finset W₀)}
    (hh : HasBaseDegrees φ ι K h) (hπ : ∀ v, π v ∈ car v)
    (hcar : ∀ a ∈ A.faces, ∃ M ∈ K, a.biUnion car ⊆ M) {u v w : V} (huv : u ≠ v)
    (he : ({u, v} : Finset V) ∈ A.faces) (hw : w ∉ A.vertices) (hcw : car w = car u ∪ car v)
    (hK : (collaredCompletion (baseUnion m₀ m₁) A car ι).IsSingularManifold)
    {P : Set (Fin 4 → WithTop (CollarVertex (BaseVertex m₀ m₁) V))}
    (hP : (collaredCompletion (baseUnion m₀ m₁) A car ι).IsOrientation P)
    (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) (l : V → G) :
    completedSum φ R ι h π car κ c₀ c₁ (A.stellarSubdivisionB {u, v} w) l
        (stellarOrientation P
          {((top u : CollarVertex (BaseVertex m₀ m₁) V) : WithTop _),
            ((top v : CollarVertex (BaseVertex m₀ m₁) V) : WithTop _)}
          (top w : CollarVertex (BaseVertex m₀ m₁) V)) =
      completedSum φ R ι h π car κ c₀ c₁ A l P := by
  classical
  set N := collaredCompletion (baseUnion m₀ m₁) A car ι with hN
  have hi := hκ.injective
  set T : V → WithTop (CollarVertex (BaseVertex m₀ m₁) V) := fun z =>
    ((top z : CollarVertex (BaseVertex m₀ m₁) V) : WithTop _) with hT
  have hTi : Function.Injective T := WithTop.coe_injective.comp top_injective
  have hwN : T w ∉ N.vertices := fun h' => hw (mem_vertices_of_top_mem h')
  have heN : ({T u, T v} : Finset _) ∈ N.faces := by
    have hr : ({top u, top v} : Finset (CollarVertex (BaseVertex m₀ m₁) V)) ∈
        (collared (baseUnion m₀ m₁) A car ι).faces :=
      Or.inl ⟨_, he, by simp [Finset.image_insert]⟩
    simpa [Finset.image_insert, T] using mem_collaredCompletion_image.2 hr
  have hcount : ∀ M : PreAbstractSimplicialComplex
      (WithTop (CollarVertex (BaseVertex m₀ m₁) V)),
      (M.map κ).vertices.ncard = M.vertices.ncard := fun M => by
    rw [vertices_map, Set.ncard_image_of_injective _ hi]
  have hmap : (collaredCompletion (baseUnion m₀ m₁) (A.stellarSubdivisionB {u, v} w) car ι).map κ =
      (N.map κ).stellarSubdivisionB {κ (T u), κ (T v)} (κ (T w)) := by
    rw [collaredCompletion_stellarSubdivisionB hcw hw, ← stellarSubdivision_map _ hi,
      Finset.image_insert, Finset.image_singleton]
  have hori : (κ ∘ ·) '' stellarOrientation P ({T u, T v} : Finset _) (T w) =
      stellarOrientation ((κ ∘ ·) '' P) {κ (T u), κ (T v)} (κ (T w)) := by
    rw [← stellarOrientation_map P hi, Finset.image_insert, Finset.image_singleton]
  have hexp : (collaredCompletion (baseUnion m₀ m₁) (A.stellarSubdivisionB {u, v} w) car
      ι).vertices.ncard =
        ((N.map κ).stellarSubdivisionB {κ (T u), κ (T v)} (κ (T w))).vertices.ncard :=
    (hcount _).symm.trans (congrArg (fun M => M.vertices.ncard) hmap)
  rw [completedSum, completedSum, hexp,
    _root_.StateSum.positionalSum_congr (congrArg (fun M => M.deletion (κ ⊤)) hmap) hori,
    show (collaredCompletion (baseUnion m₀ m₁) A car ι).vertices.ncard =
      (N.map κ).vertices.ncard from (hcount N).symm]
  have hTcar : ∀ t ∈ (N.map κ).faces, ({κ (T u), κ (T v)} : Finset ℕ) ⊆ t →
      ∃ r ∈ (collared (baseUnion m₀ m₁) A car ι).faces, top u ∈ r ∧ top v ∈ r ∧
        (∀ p ∈ t, ∃ a : CollarVertex (BaseVertex m₀ m₁) V, a ∈ r ∧ κ a = p) := by
    rintro _ ht hsub
    obtain ⟨s, hs, rfl⟩ := mem_faces_map.1 ht
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      hi.mem_finset_image] at hsub
    have htop : ⊤ ∉ s := fun h' => by
      obtain ⟨r, -, hr⟩ := exists_of_top_mem hs h'
      simpa [T] using hr hsub.1
    obtain ⟨r, hr, hrs⟩ := mem_faces_map.1
      (show s ∈ ((collared (baseUnion m₀ m₁) A car ι).map (↑)).faces by
        rw [← deletion_collaredCompletion]
        exact ⟨hs, htop⟩)
    subst hrs
    simp only [WithTop.coe_injective.mem_finset_image, T] at hsub
    exact ⟨r, hr, hsub.1, hsub.2, fun p hp => by
      simpa [Finset.mem_image] using hp⟩
  refine R.normalized_positionalSum_stellar hγ hD (hK.map_of_injOn hi.injOn)
    (hP.map_of_injOn hi.injOn)
    ⟨_, heN, by simp [Finset.image_insert]⟩
    (by rw [Finset.card_pair (hi.ne (hTi.ne huv))]) ?_ ?_
    (fun h' => by simpa [T] using hi h')
    (H := codeDeg ι h π κ l)
    (fun p q j _ hj => fst_eq_of_codeWeight_ne_zero φ R hκ hh c₀ c₁ l hj)
    (fun p q r _ _ hne => codeTriangleWeight_eq_one φ R hκ c₀ c₁ hne) ?_ ?_
  · intro h'
    obtain ⟨a, ha⟩ := exists_bottom_of_insert_mem hκ h' (x := κ (T u)) (by simp)
      (fun h'' => by simpa [T] using hi h'')
    simpa [T] using hi ha
  · rw [vertices_map]
    rintro ⟨a, ha, hae⟩
    exact hwN (hi hae ▸ ha)
  · intro t ht _ hsub
    obtain ⟨r, hr, hu, hv, hrp⟩ := hTcar t ht hsub
    have hflat := isFlatOn_liftDeg hh.flat hcar hh.mem hπ l hr (s := insert (top w) ↑r)
      fun a ha => ha.elim (fun e => Or.inr ⟨w, u, v, e, hu, hv, hcw⟩) Or.inl
    have hmem : ∀ p ∈ insert (κ (T w)) t, ∃ a : CollarVertex (BaseVertex m₀ m₁) V,
        a ∈ insert (top w) (r : Set _) ∧ κ a = p := by
      intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨_, Set.mem_insert _ _, rfl⟩
      · obtain ⟨a, ha, hap⟩ := hrp p hp
        exact ⟨a, Set.mem_insert_of_mem _ ha, hap⟩
    intro p hp q hq s hs
    obtain ⟨a, ha, rfl⟩ := hmem p hp
    obtain ⟨b, hb, rfl⟩ := hmem q hq
    obtain ⟨c, hc, rfl⟩ := hmem s hs
    simp only [codeDeg_apply hκ]
    exact hflat a ha b hb c hc
  · intro t ht _ hsub p hp q hq _ j
    obtain ⟨r, hr, hu, -, hrp⟩ := hTcar t ht hsub
    have hnb : ∀ a : CollarVertex (BaseVertex m₀ m₁) V, ∀ z,
        κ a ∈ insert (κ (T w)) t → a ≠ bottom z := by
      rintro a z hz rfl
      rcases Finset.mem_insert.1 hz with h' | h'
      · simpa [T] using hi h'
      · obtain ⟨b, hb, hbe⟩ := hrp _ h'
        obtain rfl : b = bottom z := WithTop.coe_injective (hi hbe)
        obtain ⟨-, -, ⟨hb0, -⟩ | ⟨-, hB, -⟩⟩ := mem_collared.1 hr
        · exact Finset.notMem_empty z (hb0 ▸ mem_bottomPart.2 hb)
        · exact (hB.resolve_left (Finset.ne_empty_of_mem (mem_bottomPart.2 hb))).1
            ⟨u, mem_topPart.2 hu⟩
    have hrange : ∀ z ∈ insert (κ (T w)) t,
        ∃ a : CollarVertex (BaseVertex m₀ m₁) V, κ a = z := fun z hz => by
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨_, rfl⟩
      · obtain ⟨a, -, ha⟩ := hrp z hz
        exact ⟨a, ha⟩
    obtain ⟨a, rfl⟩ := hrange p hp
    obtain ⟨b, rfl⟩ := hrange q hq
    rw [codeWeight_apply φ R hκ, codeDeg_apply hκ,
      collaredEdgeWeight_of_notMem φ R c₀ c₁ _ fun z _ ha _ => absurd ha (hnb a z hp)]

/-- **A renaming of the top keeps the normalised sum**, also with another base, code and gauge,
as long as the degrees of the edges agree. -/
theorem completedSum_map (hD : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {K : Set (Finset W₀)} (hh : HasBaseDegrees φ ι K h) (hπ : ∀ v, π v ∈ car v)
    (hcar : ∀ a ∈ A.faces, ∃ M ∈ K, a.biUnion car ⊆ M)
    {W₁ : Type*} [DecidableEq W₁] {V' : Type*} [DecidableEq V'] {ι' : BaseVertex m₀ m₁ → W₁}
    {h' : W₁ → W₁ → G} {π' : V' → W₁} {car' : V' → Finset W₁}
    {κ' : WithTop (CollarVertex (BaseVertex m₀ m₁) V') → ℕ} (hκ' : IsCollarCode κ')
    {e : V → V'} (he : Set.InjOn e A.vertices)
    (hmatch : ∀ a ∈ A.faces, ∀ σ ∈ (baseUnion m₀ m₁).faces,
      (a.image e).biUnion car' ⊆ σ.image ι' ↔ a.biUnion car ⊆ σ.image ι)
    {l : V → G} {l' : V' → G}
    (hdeg : ∀ a b, ({a, b} : Finset _) ∈ (collared (baseUnion m₀ m₁) A car ι).faces →
      liftDeg ι' h' π' l' (mapTop e a) (mapTop e b) = liftDeg ι h π l a b)
    (hK : (collaredCompletion (baseUnion m₀ m₁) A car ι).IsSingularManifold)
    {P : Set (Fin 4 → WithTop (CollarVertex (BaseVertex m₀ m₁) V))}
    (hP : (collaredCompletion (baseUnion m₀ m₁) A car ι).IsOrientation P)
    (c₀ : m₀.Col φ R) (c₁ : m₁.Col φ R) :
    completedSum φ R ι' h' π' car' κ' c₀ c₁ (A.map e) l' ((mapTopTop e ∘ ·) '' P) =
      completedSum φ R ι h π car κ c₀ c₁ A l P := by
  classical
  set N := collaredCompletion (baseUnion m₀ m₁) A car ι with hN
  have hi := hκ.injective
  have heN : Set.InjOn (mapTopTop e) N.vertices := injOn_mapTopTop he
  let f : ℕ → ℕ := fun p => κ' (mapTopTop e (Function.invFun κ p))
  have hf : ∀ a, f (κ a) = κ' (mapTopTop e a) := fun a =>
    congrArg (fun z => κ' (mapTopTop e z)) (Function.leftInverse_invFun hi a)
  have hf' : ∀ a : CollarVertex (BaseVertex m₀ m₁) V, f (κ a) = κ' (mapTop e a) := fun a => by
    rw [hf]
    rfl
  have hfκ : f ∘ κ = κ' ∘ mapTopTop e := funext hf
  have hftop : f (κ ⊤) = κ' ⊤ := by
    rw [hf]
    rfl
  have hbottom : ∀ u : BaseVertex m₀ m₁,
      f (κ (bottom u : CollarVertex (BaseVertex m₀ m₁) V)) =
        κ' (bottom u : CollarVertex (BaseVertex m₀ m₁) V') := fun u => hf' _
  have hnat : (N.map κ).map f = (N.map (mapTopTop e)).map κ' := by
    rw [map_map, map_map, hfκ]
  have htopN : (⊤ : WithTop (CollarVertex (BaseVertex m₀ m₁) V)) ∈ N.vertices :=
    ⟨Finset.singleton_nonempty _, Or.inr ⟨∅, Or.inl rfl, by simp⟩⟩
  have hfinj : Set.InjOn f (insert (κ ⊤) (N.map κ).vertices) := by
    rw [vertices_map, Set.insert_eq_of_mem (Set.mem_image_of_mem κ htopN)]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    rw [hf, hf] at hab
    rw [heN ha hb (hκ'.injective hab)]
  have hcount₀ : (N.map (mapTopTop e)).vertices.ncard = N.vertices.ncard := by
    rw [vertices_map, heN.ncard_image]
  have hmap : ((collaredCompletion (baseUnion m₀ m₁) (A.map e) car' ι').map κ').deletion (κ' ⊤) =
      ((N.map κ).map f).deletion (f (κ ⊤)) := by
    rw [collaredCompletion_map hmatch, ← hN, hnat, hftop]
  have hori : (κ' ∘ ·) '' ((mapTopTop e ∘ ·) '' P) = (f ∘ ·) '' ((κ ∘ ·) '' P) := by
    simp only [Set.image_image, ← Function.comp_assoc, hfκ]
  rw [completedSum, completedSum, _root_.StateSum.positionalSum_congr hmap hori,
    show (collaredCompletion (baseUnion m₀ m₁) (A.map e) car' ι').vertices.ncard =
      N.vertices.ncard by rw [collaredCompletion_map hmatch, ← hN, hcount₀]]
  refine congrArg _ (R.positionalSum_map_deletion hD (hK.map_of_injOn hi.injOn)
    (hP.map_of_injOn hi.injOn) hfinj ?_ (H := codeDeg ι h π κ l)
    (H' := codeDeg ι' h' π' κ' l') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · intro p q hpq hp hq hm
    obtain ⟨u, rfl⟩ := exists_bottom_of_insert_mem hκ hm (x := p) (by simp) hp
    obtain ⟨v, rfl⟩ := exists_bottom_of_insert_mem hκ hm (x := q) (by simp) hq
    rw [hbottom, hbottom]
    rcases lt_trichotomy u v with huv | huv | huv
    · exact hκ'.bottom_lt u v huv
    · exact absurd (huv ▸ hpq) (lt_irrefl _)
    · exact absurd (hκ.bottom_lt v u huv) (lt_asymm hpq)
  · intro p q hm
    obtain ⟨a, b, rfl, rfl, hab⟩ := exists_pair_of_mem_deletion hκ hm
    rw [hf', hf', codeDeg_apply hκ', codeDeg_apply hκ, hdeg a b hab]
  · intro p q hm
    obtain ⟨a, b, rfl, rfl, hab⟩ := exists_pair_of_mem_deletion hκ hm
    rw [codeDeg_apply hκ, codeDeg_apply hκ, liftDeg_swap hh.flat hcar hh.mem hπ l hab]
  · exact fun p q j _ _ hj => fst_eq_of_codeWeight_ne_zero φ R hκ hh c₀ c₁ l hj
  · intro p q _ hm hp hq
    obtain ⟨u, rfl⟩ := exists_bottom_of_insert_mem hκ hm (x := p) (by simp) hp
    obtain ⟨v, rfl⟩ := exists_bottom_of_insert_mem hκ hm (x := q) (by simp) hq
    obtain ⟨a, b, ha, hb, hab⟩ := exists_pair_of_mem_deletion hκ (A := A) (car := car) (ι := ι)
      (x := κ (bottom u : CollarVertex (BaseVertex m₀ m₁) V))
      (y := κ (bottom v : CollarVertex (BaseVertex m₀ m₁) V))
      ⟨mem_faces_of_subset hm (Finset.subset_insert _ _) (Finset.insert_nonempty _ _),
        by simp [hp.symm, hq.symm]⟩
    obtain rfl := WithTop.coe_injective (hi ha)
    obtain rfl := WithTop.coe_injective (hi hb)
    rw [hf', hf', codeWeight_apply φ R hκ', codeWeight_apply φ R hκ,
      collaredEdgeWeight_mapTop, hdeg _ _ hab]
  · intro p q _ hm hne
    obtain ⟨a, b, rfl, rfl, -⟩ := exists_pair_of_mem_deletion hκ hm
    intro j
    convert codeWeight_eq_ite φ R hκ c₀ c₁ l hne j
  · intro p q _ hm hne j
    obtain ⟨a, b, rfl, rfl, -⟩ := exists_pair_of_mem_deletion hκ hm
    rw [hf', hf']
    have hne' : ({κ' ⊤, κ' (mapTop e a), κ' (mapTop e b)} : Finset ℕ) ∉
        ((collaredCompletion (baseUnion m₀ m₁) (A.map e) car' ι').map κ').faces := by
      rw [collaredCompletion_map hmatch]
      intro hm'
      obtain ⟨z₁, hz₁⟩ := exists_bottom_of_insert_mem hκ' (A := A.map e) (car := car') (ι := ι')
        (by rw [collaredCompletion_map hmatch]; exact hm') (x := κ' (mapTop e a)) (by simp)
        (hκ'.injective.ne WithTop.coe_ne_top)
      obtain ⟨z₂, hz₂⟩ := exists_bottom_of_insert_mem hκ' (A := A.map e) (car := car') (ι := ι')
        (by rw [collaredCompletion_map hmatch]; exact hm') (x := κ' (mapTop e b)) (by simp)
        (hκ'.injective.ne WithTop.coe_ne_top)
      obtain rfl := mapTop_eq_bottom.1 (WithTop.coe_injective (hκ'.injective hz₁)).symm
      obtain rfl := mapTop_eq_bottom.1 (WithTop.coe_injective (hκ'.injective hz₂)).symm
      have hab : ({bottom z₁, bottom z₂} : Finset (CollarVertex (BaseVertex m₀ m₁) V)) ∈
          (collared (baseUnion m₀ m₁) A car ι).faces := by
        obtain ⟨a', b', ha', hb', h⟩ := exists_pair_of_mem_deletion hκ hm
        obtain rfl := WithTop.coe_injective (hi ha')
        obtain rfl := WithTop.coe_injective (hi hb')
        exact h
      have hL := bottomPart_mem hab (Finset.mem_insert_self _ _)
      refine hne ⟨_, insert_top_mem (mem_faces_of_subset hL (s := bottomPart _)
        (t := {z₁, z₂}) ?_ (Finset.insert_nonempty _ _)), by simp [Finset.image_insert]⟩
      simp [Finset.insert_subset_iff]
    convert codeWeight_eq_ite φ R hκ' c₀ c₁ l' hne' j
  · intro p q r _ _ hp hq hr hm
    obtain ⟨u, rfl⟩ := exists_bottom_of_insert_mem hκ hm (x := p) (by simp) hp
    obtain ⟨v, rfl⟩ := exists_bottom_of_insert_mem hκ hm (x := q) (by simp) hq
    obtain ⟨z, rfl⟩ := exists_bottom_of_insert_mem hκ hm (x := r) (by simp) hr
    rw [hf', hf', hf', codeTriangleWeight_apply φ R hκ', codeTriangleWeight_apply φ R hκ,
      collaredTriangleWeight_mapTop]
  · exact fun p q r _ _ _ hne => codeTriangleWeight_eq_one φ R hκ c₀ c₁ hne
  · intro p q r _ _ _ hne
    rw [hnat, hftop, ← collaredCompletion_map hmatch] at hne
    exact codeTriangleWeight_eq_one φ R hκ' c₀ c₁ hne

end Sum

end HQFT.StateSum

end
