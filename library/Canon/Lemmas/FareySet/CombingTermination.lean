import Canon.Lemmas.FareySet.Combing
import Mathlib.Data.Set.Card
import Mathlib.Order.WellFounded
import Mathlib.Data.Prod.Lex

/-!
# Termination of the combing of ideal triangulations

The steps of a combing (`FareySet.IdealTriangulation.Combing.Step`) cannot be iterated for ever.
Along a step the set of missing edges of the base does not grow. While the first missing edge
stays missing, its chosen lift `x y` keeps its origin `x`, and the number of lifts of edges
crossed by `x y`, *not counting the translates of the two sides at `x` of the first triangle*,
decreases: a step removes the translates of the far side `u v` of the first triangle `x u v` and
starts counting the translates of one near side, say `x v`; as `x y` crosses none of its own
translates, it crosses the translate `g u, g v` whenever it crosses `g x, g v`, and it crosses
`u v` but not `x v`. (The total number of crossings may increase along a step.)

## Main results

* `FareySet.IdealTriangulation.IsFirstTriangle.crosses_smul_far`: a geodesic disjoint from its
  translates that crosses a translate of a near side of its first triangle crosses the
  corresponding translate of the far side.
* `FareySet.IdealTriangulation.IsFirstTriangle.exists_ncard_crossed_lt`: the count above decreases
  along an exchange in the far side of the first triangle.
* `FareySet.IdealTriangulation.Combing.Step.height_lt`: the count above decreases along a step
  that keeps the first missing edge missing.
* `FareySet.IdealTriangulation.Combing.step_wellFounded`: for finitely many edges, the steps of a
  combing form a well-founded relation.
-/

namespace FareySet

variable {C : Type*} [CircularOrder C]

/-- Let the pair `x y` leave `x` between `u` and `v`. A pair `x' y'` that does not cross `x y`
and crosses `x u` or `x v` also crosses `u v`. -/
theorem crosses_far_of_crosses_near {x y u v x' y' z : C} (h1 : sbtw x u y) (h2 : sbtw y v x)
    (hz : z = u ∨ z = v) (hn : ¬ Crosses s(x, y) s(x', y'))
    (hc : Crosses s(x', y') s(x, z)) : Crosses s(x', y') s(u, v) := by
  rw [crosses_iff] at *
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw x
  have b1 := hbot u
  have b2 := hbot v
  have b3 := hbot y
  have b4 := hbot x'
  have b5 := hbot y'
  rcases hz with rfl | rfl
  · simp only [hL] at *
    grind
  · simp only [hL] at *
    grind

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] {G : Type*} [Group G]
  [MulAction G C] [IsFareyAction G C] {ι : Type*}
variable {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {E' : Type*} [TopologicalSpace E'] [MulAction G E']
  [SimplyConnectedSpace E'] {p' : E' → S'} {cusp' : C → Filter E'}

section Count

variable {T T' : IdealTriangulation G p cusp ι} {k : ι} {x y u v : C}

/-- A geodesic `x y` that crosses none of its translates and crosses the translate by `g` of a
side at `x` of its first triangle `x u v` crosses the translate by `g` of the far side `u v`. -/
theorem IsFirstTriangle.crosses_smul_far (hft : T.IsFirstTriangle x y u v)
    (hs : ∀ g : G, ¬ Crosses s(x, y) s(g • x, g • y)) {g : G} {z : C} (hz : z = u ∨ z = v)
    (hc : Crosses s(x, y) s(g • x, g • z)) : Crosses s(x, y) s(g • u, g • v) := by
  have h1 : Crosses s(g⁻¹ • x, g⁻¹ • y) s(x, z) := by
    have h := (crosses_map_smul_iff g⁻¹).mpr hc
    rwa [Sym2.map_mk, Sym2.map_mk, inv_smul_smul, inv_smul_smul] at h
  have h2 := crosses_far_of_crosses_near hft.1 hft.2.1 hz (hs g⁻¹) h1
  have h3 := (crosses_map_smul_iff g).mpr h2
  rwa [Sym2.map_mk, Sym2.map_mk, smul_inv_smul, smul_inv_smul] at h3

/-- The count that decreases along a step of a combing. Let `x u v` be the first triangle of the
geodesic `x y`, which crosses none of its translates, and let `T'` be the diagonal exchange of `T`
in the far side `u v`. The lifts of edges of `T'` crossed by `x y`, other than the translates of
the new edge and of the near side `x p`, are fewer than the lifts of edges of `T` crossed by `x y`
other than the translates of the two near sides `x p` and `x z`. -/
theorem IsFirstTriangle.ncard_crossed_lt {p z : C} (hf : T.IsFlip T' k)
    (hft : T.IsFirstTriangle x y u v) (hk : T.label s(u, v) = some k)
    (hs : ∀ g : G, ¬ Crosses s(x, y) s(g • x, g • y))
    (hpz : (p = u ∧ z = v) ∨ (p = v ∧ z = u))
    (hp : T.label s(x, p) ≠ some k) (hz : T.label s(x, z) ≠ some k) :
    {t : Sym2 C | T'.IsEdge t ∧ Crosses s(x, y) t ∧ T'.label t ≠ T.label s(x, p) ∧
        T'.label t ≠ some k}.ncard <
      {t : Sym2 C | T.IsEdge t ∧ Crosses s(x, y) t ∧ T.label t ≠ T.label s(x, p) ∧
        T.label t ≠ T.label s(x, z)}.ncard := by
  classical
  set A : Set (Sym2 C) := {t | T.IsEdge t ∧ Crosses s(x, y) t ∧ T.label t ≠ T.label s(x, p) ∧
    T.label t ≠ T.label s(x, z)} with hA
  set A' : Set (Sym2 C) := {t | T'.IsEdge t ∧ Crosses s(x, y) t ∧
    T'.label t ≠ T.label s(x, p) ∧ T'.label t ≠ some k} with hA'
  have hzuv : z = u ∨ z = v := by
    rcases hpz with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr h
    · exact Or.inl h
  have hxz : T.IsEdge s(x, z) := by
    rcases hzuv with rfl | rfl
    · exact hft.2.2.2.1
    · exact hft.2.2.2.2
  obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hxz
  have hfin : A.Finite := (T.finite_crosses s(x, y)).subset fun t ht => ⟨ht.1, ht.2.1⟩
  have huvA : s(u, v) ∈ A :=
    ⟨hft.2.2.1, hft.crosses, by rw [hk]; exact fun h => hp h.symm,
      by rw [hk]; exact fun h => hz h.symm⟩
  have hlab : ∀ t ∈ A', T.label t = T'.label t := fun t ht =>
    hf.symm.label_eq_of_label_ne ht.1 ht.2.2.2
  have hfix : ∀ g₁ g₂ : G, s(g₁ • u, g₁ • v) = s(g₂ • u, g₂ • v) → g₁ = g₂ := by
    intro g₁ g₂ he
    have h1 : Sym2.map (fun a => (g₂⁻¹ * g₁) • a) s(u, v) = s(u, v) := by
      have h2 := congrArg (Sym2.map fun a => g₂⁻¹ • a) he
      rw [Sym2.map_mk, Sym2.map_mk, inv_smul_smul, inv_smul_smul] at h2
      rw [Sym2.map_mk, mul_smul, mul_smul]
      exact h2
    have h3 := eq_one_of_map_smul_eq (by simpa using hft.2.2.1.ne) h1
    exact (inv_mul_eq_one.mp h3).symm
  let f : Sym2 C → Sym2 C := fun t =>
    if h : ∃ g : G, t = s(g • x, g • z) then s(h.choose • u, h.choose • v) else t
  have hmaps : ∀ t ∈ A', f t ∈ A \ {s(u, v)} := by
    intro t ht
    by_cases h : ∃ g : G, t = s(g • x, g • z)
    · have hft' : f t = s(h.choose • u, h.choose • v) := dif_pos h
      have hg := h.choose_spec
      have hc : Crosses s(x, y) s(h.choose • x, h.choose • z) := by
        rw [← hg]
        exact ht.2.1
      have hl : T.label s(h.choose • u, h.choose • v) = some k := by
        rw [T.label_smul_mk]
        exact hk
      rw [hft']
      refine ⟨⟨T.isEdge_of_label_eq_some hl, hft.crosses_smul_far hs hzuv hc,
        by rw [hl]; exact fun h => hp h.symm, by rw [hl]; exact fun h => hz h.symm⟩, ?_⟩
      intro he
      have h1 : h.choose = 1 := by
        have h2 : s(h.choose • u, h.choose • v) = s((1 : G) • u, (1 : G) • v) := by
          rw [one_smul, one_smul]
          exact he
        exact hfix _ _ h2
      rw [h1, one_smul, one_smul] at hc
      exact not_crosses_of_mem (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x z) hc
    · have hft' : f t = t := dif_neg h
      rw [hft']
      refine ⟨⟨?_, ht.2.1, ?_, ?_⟩, ?_⟩
      · have h1 := ht.1
        unfold IsEdge at h1 ⊢
        rw [hlab t ht]
        exact h1
      · rw [hlab t ht]
        exact ht.2.2.1
      · rw [hd]
        intro hl
        exact h ((label_eq_some_iff_exists_smul hd t).mp hl)
      · intro he
        have h1 : t = s(u, v) := he
        have h2 := hlab t ht
        rw [h1, hk] at h2
        rw [h1] at ht
        exact ht.2.2.2 h2.symm
  have hinj : Set.InjOn f A' := by
    intro t₁ h₁ t₂ h₂ he
    have key : ∀ t ∈ A', ∀ g : G, t ≠ s(g • u, g • v) := by
      intro t ht g hg
      have h2 := hlab t ht
      rw [hg, T.label_smul_mk, hk] at h2
      rw [hg] at ht
      exact ht.2.2.2 h2.symm
    by_cases c1 : ∃ g : G, t₁ = s(g • x, g • z)
    · have e1 : f t₁ = s(c1.choose • u, c1.choose • v) := dif_pos c1
      by_cases c2 : ∃ g : G, t₂ = s(g • x, g • z)
      · have e2 : f t₂ = s(c2.choose • u, c2.choose • v) := dif_pos c2
        rw [e1, e2] at he
        have h3 := hfix _ _ he
        rw [c1.choose_spec, c2.choose_spec, h3]
      · have e2 : f t₂ = t₂ := dif_neg c2
        rw [e1, e2] at he
        exact absurd he.symm (key t₂ h₂ _)
    · have e1 : f t₁ = t₁ := dif_neg c1
      by_cases c2 : ∃ g : G, t₂ = s(g • x, g • z)
      · have e2 : f t₂ = s(c2.choose • u, c2.choose • v) := dif_pos c2
        rw [e1, e2] at he
        exact absurd he (key t₁ h₁ _)
      · have e2 : f t₂ = t₂ := dif_neg c2
        rw [e1, e2] at he
        exact he
  calc A'.ncard ≤ (A \ {s(u, v)}).ncard :=
        Set.ncard_le_ncard_of_injOn f hmaps hinj (hfin.subset Set.sdiff_subset)
    _ < A.ncard := Set.ncard_sdiff_singleton_lt_of_mem huvA hfin

/-- Let the geodesic `x y` cross none of its translates and let `T'` be the diagonal exchange of
`T` in the far side `u v` of its first triangle `x u v`. Unless `x y` is an edge of `T'`, it has a
first triangle `x u' v'` in `T'`, and it crosses fewer lifts of edges of `T'` other than the
translates of `x u'` and `x v'` than lifts of edges of `T` other than those of `x u` and
`x v`. -/
theorem IsFirstTriangle.exists_ncard_crossed_lt (hf : T.IsFlip T' k)
    (hft : T.IsFirstTriangle x y u v) (hk : T.label s(u, v) = some k)
    (hs : ∀ g : G, ¬ Crosses s(x, y) s(g • x, g • y)) (hm : ¬ T'.IsEdge s(x, y)) :
    ∃ u' v', T'.IsFirstTriangle x y u' v' ∧
      {t : Sym2 C | T'.IsEdge t ∧ Crosses s(x, y) t ∧ T'.label t ≠ T'.label s(x, u') ∧
          T'.label t ≠ T'.label s(x, v')}.ncard <
        {t : Sym2 C | T.IsEdge t ∧ Crosses s(x, y) t ∧ T.label t ≠ T.label s(x, u) ∧
          T.label t ≠ T.label s(x, v)}.ncard := by
  obtain ⟨w, hq, hw⟩ := hft.exists_isLiftedSquare
  have hq' := hf.isLiftedSquare hq hk
  have hxw := hf.label_diagonal hq hk
  obtain ⟨s1, -, -, s4⟩ := hf.label_side_ne hq hk
  rw [Sym2.eq_swap] at s4
  have hyw : y ≠ w := by
    rintro rfl
    exact hm (T'.isEdge_of_label_eq_some hxw)
  have hxu' : T'.label s(x, u) = T.label s(x, u) := hf.label_eq_of_label_ne hft.2.2.2.1 s1
  have hxv' : T'.label s(x, v) = T.label s(x, v) := hf.label_eq_of_label_ne hft.2.2.2.2 s4
  obtain ⟨q1, q2, e1, e2, e3, e4, e5⟩ := hq'
  rw [Sym2.eq_swap] at e3 e5
  have hord : sbtw x u w ∧ sbtw w v x := ⟨hq.1, hq.2.1⟩
  rcases hw with hw | hw | hw
  · have hft' : T'.IsFirstTriangle x y u w := by
      refine ⟨hft.1, ?_, e1, e4, e5⟩
      obtain ⟨h1, h2, -⟩ := hft
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw x
      have b1 := hbot u
      have b2 := hbot v
      have b3 := hbot w
      have b4 := hbot y
      simp only [hL] at *
      grind
    refine ⟨u, w, hft', ?_⟩
    rw [hxu', hxw]
    exact hft.ncard_crossed_lt hf hk hs (Or.inl ⟨rfl, rfl⟩) s1 s4
  · exact absurd hw hyw
  · have hft' : T'.IsFirstTriangle x y w v := by
      refine ⟨?_, hft.2.1, e2, e5, e3⟩
      obtain ⟨h1, h2, -⟩ := hft
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw x
      have b1 := hbot u
      have b2 := hbot v
      have b3 := hbot w
      have b4 := hbot y
      simp only [hL] at *
      grind
    refine ⟨w, v, hft', ?_⟩
    rw [hxv', hxw]
    convert hft.ncard_crossed_lt hf hk hs (Or.inr ⟨rfl, rfl⟩) s4 s1 using 3 <;>
      exact funext fun t => propext (by tauto)

end Count

namespace Combing

variable (D : Combing G p' cusp' ι)

/-- The number of edges of the base that are missing in the triangulation `T`. -/
noncomputable def missingCount (T : IdealTriangulation G p cusp ι) : ℕ :=
  {j | D.Missing T j}.ncard

/-- The *height* of a triangulation `T` in which an edge of the base is missing: the number of
lifts of edges of `T` crossed by the chosen lift of the first missing edge of the base, other
than the translates of the two sides at its origin of its first triangle. -/
noncomputable def height (T : IdealTriangulation G p cusp ι) : ℕ :=
  {t : Sym2 C | ∃ j u v, D.IsStage T j ∧ T.IsFirstTriangle (D.src j) (D.tgt j) u v ∧
    T.IsEdge t ∧ Crosses s(D.src j, D.tgt j) t ∧ T.label t ≠ T.label s(D.src j, u) ∧
    T.label t ≠ T.label s(D.src j, v)}.ncard

variable {D} {T T' : IdealTriangulation G p cusp ι} {j : ι}

/-- The height, computed with the first missing edge and its first triangle. -/
theorem height_eq (hj : D.IsStage T j) {u v : C}
    (hft : T.IsFirstTriangle (D.src j) (D.tgt j) u v) :
    D.height T = {t : Sym2 C | T.IsEdge t ∧ Crosses s(D.src j, D.tgt j) t ∧
      T.label t ≠ T.label s(D.src j, u) ∧ T.label t ≠ T.label s(D.src j, v)}.ncard := by
  unfold height
  congr 1
  ext t
  constructor
  · rintro ⟨j', u', v', hj', hft', h⟩
    obtain rfl := hj.unique hj'
    obtain ⟨rfl, rfl⟩ := hft.unique hft'
    exact h
  · intro h
    exact ⟨j, u, v, hj, hft, h⟩

/-- A step does not make an edge of the base missing. -/
theorem Step.missing_subset (hs : D.Step T T') : {l | D.Missing T' l} ⊆ {l | D.Missing T l} := by
  obtain ⟨j, u, v, k, hj, hft, hk, hf⟩ := hs
  intro l hl
  by_contra hn
  exact not_missing_of_isFlip hf hk hft.crosses hn hl

/-- A step that keeps the first missing edge missing lowers the height. -/
theorem Step.height_lt (hs : D.Step T T') (hj : D.IsStage T j) (hm : D.Missing T' j) :
    D.height T' < D.height T := by
  obtain ⟨j', u, v, k, hj', hft, hk, hf⟩ := hs
  obtain rfl := hj.unique hj'
  obtain ⟨u', v', hft', h⟩ :=
    hft.exists_ncard_crossed_lt hf hk (D.not_crosses_smul j j) hm
  rw [height_eq (hj.of_isFlip hf hk hft.crosses hm) hft', height_eq hj hft]
  exact h

/-- **Termination of the combing.** On a surface with finitely many edges, the steps of a combing
form a well-founded relation: there is no infinite sequence of steps. -/
theorem step_wellFounded [Finite ι] (D : Combing G p' cusp' ι) :
    WellFounded fun T' T : IdealTriangulation G p cusp ι => D.Step T T' := by
  have h : ∀ T T' : IdealTriangulation G p cusp ι, D.Step T T' →
      Prod.Lex (· < ·) (· < ·) (D.missingCount T', D.height T')
        (D.missingCount T, D.height T) := by
    intro T T' hs
    have hsub := hs.missing_subset
    obtain ⟨j, u, v, k, hj, hft, hk, hf⟩ := id hs
    by_cases hm : D.Missing T' j
    · rcases (Set.ncard_le_ncard hsub (Set.toFinite _)).lt_or_eq with hlt | heq
      · exact Prod.Lex.left _ _ hlt
      · have h1 : D.missingCount T' = D.missingCount T := heq
        rw [h1]
        exact Prod.Lex.right _ (hs.height_lt hj hm)
    · refine Prod.Lex.left _ _ (Set.ncard_lt_ncard ⟨hsub, fun hsup => hm (hsup hj.1)⟩
        (Set.toFinite _))
  exact Subrelation.wf (fun {T' T} hs => h T T' hs)
    (InvImage.wf (fun T => (D.missingCount T, D.height T))
      (WellFounded.prod_lex wellFounded_lt wellFounded_lt))

end Combing

end IdealTriangulation

end FareySet
