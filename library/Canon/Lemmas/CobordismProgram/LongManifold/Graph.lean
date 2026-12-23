import Canon.Lemmas.CobordismProgram.LongManifold.Reparam
import Canon.Lemmas.CobordismProgram.StructuredFamily

/-!
# Structured families pulled back along maps of the height

A structured family is recorded by its graph in `ℝ^∞`.  Its pullback along `(v, u, s) ↦
(v, φ u s, s)` is described on graphs with no choice of a finite dimensional euclidean space
(`CobordismProgram.LongManifold.graphMove`): the structure at a vertical vector of the pullback is
the value of the old structure at its orthogonal projection.

## Main definitions

* `CobordismProgram.LongManifold.IsRegularLevel G p`: the height is regular at the points of the
  graph over `p`.
* `CobordismProgram.LongManifold.graphMove φ φ' G`: the pullback.

## Main results

* `CobordismProgram.LongManifold.isStructuredFamily_graphMove`: it is a structured family.
* `CobordismProgram.LongManifold.isRegularLevel_graphMove`: regular levels pull back.
-/

open Bundle HigherBord Module Set

namespace CobordismProgram.LongManifold

variable {X : Type} {F : Type} {E : X → Type} {r d l : ℕ}

/-- The inner product of two sequences, meant for sequences with finite support. -/
noncomputable def dotInf (a b : ℕ → ℝ) : ℝ := ∑ᶠ i, a i * b i

/-- The inner product of vectors extended by zero. -/
theorem dotInf_extendZero (r : ℕ) (a b : Fin r → ℝ) :
    dotInf (extendZero r a) (extendZero r b) = ∑ i, a i * b i := by
  rw [dotInf, finsum_eq_sum_of_support_subset _ (s := Finset.range r) ?_,
    ← Fin.sum_univ_eq_sum_range]
  · exact Finset.sum_congr rfl fun i _ => by simp [extendZero]
  · intro i hi
    rw [Function.mem_support] at hi
    rw [Finset.coe_range, mem_Iio]
    by_contra h
    exact hi (by simp [extendZero, h])

/-- Extension by zero commutes with differences. -/
theorem extendZero_sub (r : ℕ) (a b : Fin r → ℝ) :
    extendZero r a - extendZero r b = extendZero r (a - b) := by
  funext i
  by_cases h : i < r <;> simp [extendZero, h]

/-- The point of `ℝ × |Δ^l|_e` to which `φ` moves a point. -/
def moveBase (φ : ℝ → (Fin (l + 1) → ℝ) → ℝ) (p : (Fin 1 → ℝ) × ExtSimplex l) :
    (Fin 1 → ℝ) × ExtSimplex l :=
  (fun _ => φ (p.1 0) p.2.1, p.2)

/-- The point of `ℝ^∞ × ℝ × |Δ^l|_e` to which `φ` moves a point. -/
def movePoint (φ : ℝ → (Fin (l + 1) → ℝ) → ℝ) (y : TotalInf 1 l) : TotalInf 1 l :=
  (y.1, moveBase φ y.2)

/-- At each point of the graph over `p` some vertical vector is not horizontal: the height is
regular there. -/
def IsRegularLevel (G : Set (GraphInf F E 1 l)) (p : (Fin 1 → ℝ) × ExtSimplex l) : Prop :=
  ∀ z ∈ G, z.1.1.2 = p → ∃ w ∈ G, w.1.1 = z.1.1 ∧ w.1.2.2 0 ≠ 0

/-- The pullback of the graph of a structured family along the map of heights `φ` with derivative
`φ'`: a vector `(v, t)` is vertical where `(v, φ' t)` is, and its image is the image of its
orthogonal projection. -/
def graphMove (φ φ' : ℝ → (Fin (l + 1) → ℝ) → ℝ) (G : Set (GraphInf F E 1 l)) :
    Set (GraphInf F E 1 l) :=
  {z | ∃ w ∈ G, ∃ w₁ ∈ G, w.1.1 = movePoint φ z.1.1 ∧ w₁.1.1 = movePoint φ z.1.1 ∧
    w₁.1.2 = (z.1.2.1, φ' (z.1.1.2.1 0) z.1.1.2.2.1 • z.1.2.2) ∧ w.2 = z.2 ∧
    ∀ w₂ ∈ G, w₂.1.1 = movePoint φ z.1.1 →
      dotInf (z.1.2.1 - w.1.2.1) w₂.1.2.1 + (z.1.2.2 0 - w.1.2.2 0) * w₂.1.2.2 0 = 0}

variable {φ φ' : ℝ → (Fin (l + 1) → ℝ) → ℝ} {n : ℕ} {M : Set (Total r 1 l)}

/-- The height is regular at a point exactly when some vertical vector there is not
horizontal. -/
theorem isCutAt_iff (hM : IsSubmersed n M) {x : Total r 1 l} (hx : x ∈ M) :
    IsCutAt n M x ↔ ∃ v ∈ verticalSpace M x, v.2 0 ≠ 0 := by
  have hx' : x.toAmbient ∈ Total.toAmbient '' M := ⟨x, hx, rfl⟩
  obtain ⟨hloc, hrange⟩ := (isSubmersiveOnAt_iff_map_tangentSpace hx').1 (hM x hx)
  constructor
  · intro h
    have hT := ((isSubmersiveOnAt_iff_map_tangentSpace hx').1 h).2
    have hw : ((fun _ => 1, 0) : ({j : Fin 1 // 0 ≤ j} → ℝ) × (Fin (l + 1) → ℝ)) ∈
        Submodule.prod ⊤ (simplexDirection l) := ⟨trivial, Submodule.zero_mem _⟩
    rw [← hT] at hw
    obtain ⟨k, hk, hke⟩ := hw
    have hk1 : k.2.1 0 = 1 := congrFun (congrArg Prod.fst hke) ⟨0, le_rfl⟩
    have hk2 : k.2.2 = 0 := congrArg Prod.snd hke
    refine ⟨(k.1, k.2.1), ?_, hk1.trans_ne one_ne_zero⟩
    rw [mem_verticalSpace_iff]
    have he : ((k.1, k.2.1, 0) : Ambient r 1 l) = k := Prod.ext rfl (Prod.ext rfl hk2.symm)
    rw [he]
    exact hk
  · rintro ⟨v, hv, hne⟩
    refine (isSubmersiveOnAt_iff_map_tangentSpace hx').2 ⟨hloc, le_antisymm ?_ ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      refine ⟨trivial, ?_⟩
      rw [← hrange]
      exact ⟨e, he, rfl⟩
    · rintro ⟨u, h⟩ ⟨-, hh⟩
      have hh' : h ∈ simplexDirection l := hh
      rw [← hrange] at hh'
      obtain ⟨e, he, rfl⟩ := hh'
      have hv' : ((v.1, v.2, 0) : Ambient r 1 l) ∈
          tangentSpace (Total.toAmbient '' M) x.toAmbient := hv
      refine ⟨e + ((u ⟨0, le_rfl⟩ - e.2.1 0) / v.2 0) • (v.1, v.2, 0),
        Submodule.add_mem _ he (Submodule.smul_mem _ _ hv'), ?_⟩
      refine Prod.ext (funext fun j => ?_) (by simp [cutProj, simplexProj])
      rw [Subsingleton.elim j ⟨0, le_rfl⟩]
      simp [cutProj, div_mul_cancel₀ _ hne]

/-- Regular levels of the graph are levels where the height is regular on the family. -/
theorem isRegularLevel_bundleGraph_iff (hM : IsSubmersed n M)
    (f : verticalBundle M → TotalSpace F E) (p : (Fin 1 → ℝ) × ExtSimplex l) :
    IsRegularLevel (bundleGraph f) p ↔ ∀ x ∈ M, x.2 = p → IsCutAt n M x := by
  constructor
  · intro h x hx hxp
    obtain ⟨w, ⟨q, rfl⟩, hw, hne⟩ := h _ ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩ hxp
    have hqx : q.1.1 = x := Total.toInf_injective hw
    exact (isCutAt_iff hM hx).2 ⟨q.1.2, hqx ▸ q.2.2, hne⟩
  · rintro h z ⟨q, rfl⟩ hzp
    obtain ⟨v, hv, hne⟩ := (isCutAt_iff hM q.2.1).1 (h q.1.1 q.2.1 hzp)
    exact ⟨_, ⟨⟨(q.1.1, v), q.2.1, hv⟩, rfl⟩, rfl, hne⟩

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]

/-- The pullback of the graph of a bundle map is the graph of a bundle map on the pullback of
the family. -/
theorem exists_isBundleMap_graphMove (hφ : IsReparam φ φ') (hM : IsSubmersed n M)
    (hnonneg : ∀ u s, 0 ≤ φ' u s) {f : verticalBundle M → TotalSpace F E}
    (hf : IsBundleMap F M f)
    (hreg : ∀ x ∈ move φ ⁻¹' M, φ' (x.2.1 0) x.2.2.1 ≠ 0 ∨ IsCutAt n M (move φ x)) :
    ∃ g : verticalBundle (move φ ⁻¹' M) → TotalSpace F E, IsBundleMap F (move φ ⁻¹' M) g ∧
      bundleGraph g = graphMove φ φ' (bundleGraph f) := by
  obtain ⟨hfc, hL⟩ := hf
  let ψ : verticalBundle (move φ ⁻¹' M) → verticalBundle M := fun p =>
    ⟨(move φ p.1.1, verticalProjection M (move φ p.1.1) p.1.2), p.2.1,
      verticalProjection_mem _ _⟩
  refine ⟨f ∘ ψ, ⟨hfc.comp (continuous_verticalProjection_move hφ hM), fun x => ?_⟩, ?_⟩
  · obtain ⟨b, L, hLb⟩ := hL ⟨move φ x.1, x.2⟩
    exact ⟨b, (moveVertical hφ hM hnonneg hreg x.2).trans L,
      fun v => hLb (moveVertical hφ hM hnonneg hreg x.2 v)⟩
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    have hv := (mem_verticalSpace_preimage_move hφ hM q.2.1 (hreg _ q.2.1)).1 q.2.2
    refine ⟨_, ⟨ψ q, rfl⟩, _, ⟨⟨(move φ q.1.1, _), q.2.1, hv⟩, rfl⟩, rfl, rfl, rfl, rfl, ?_⟩
    rintro _ ⟨q₂, rfl⟩ hq₂
    have hx₂ : q₂.1.1 = move φ q.1.1 := Total.toInf_injective hq₂
    have h0 : verticalProjection M (move φ q.1.1)
        (q.1.2 - verticalProjection M (move φ q.1.1) q.1.2) = 0 := by
      rw [map_sub, verticalProjection_eq_self (verticalProjection_mem _ _), sub_self]
    have h := sum_mul_eq_zero_of_verticalProjection_eq_zero h0 (w := q₂.1.2) (hx₂ ▸ q₂.2.2)
    simp only [extendZero_sub, dotInf_extendZero]
    rw [Fin.sum_univ_one] at h
    exact h
  · rintro ⟨_, ⟨q, rfl⟩, _, ⟨q₁, rfl⟩, hq, hq₁, hvec, hval, horth⟩
    let x : Total r 1 l := (q.1.1.1, z.1.1.2)
    have hx1 : extendZero r q.1.1.1 = z.1.1.1 := congrArg Prod.fst hq
    have hqx : q.1.1 = move φ x := Prod.ext rfl (congrArg Prod.snd hq :)
    have hxM : x ∈ move φ ⁻¹' M := show move φ x ∈ M from hqx ▸ q.2.1
    have hq₁x : q₁.1.1 = move φ x := (Total.toInf_injective (hq₁.trans hq.symm)).trans hqx
    let v : (Fin r → ℝ) × (Fin 1 → ℝ) := (q₁.1.2.1, z.1.2.2)
    have hv1 : extendZero r q₁.1.2.1 = z.1.2.1 := congrArg Prod.fst hvec
    have hv2 : q₁.1.2.2 = φ' (z.1.1.2.1 0) z.1.1.2.2.1 • z.1.2.2 := congrArg Prod.snd hvec
    have hv : v ∈ verticalSpace (move φ ⁻¹' M) x := by
      rw [mem_verticalSpace_preimage_move hφ hM hxM (hreg _ hxM), ← hq₁x]
      have he : (v.1, φ' (x.2.1 0) x.2.2.1 • v.2) = q₁.1.2 := Prod.ext rfl hv2.symm
      rw [he]
      exact q₁.2.2
    refine ⟨⟨(x, v), hxM, hv⟩, ?_⟩
    have hP : verticalProjection M (move φ x) v = q.1.2 := by
      refine verticalProjection_eq_of_orthogonal (hqx ▸ q.2.2) fun u hu => ?_
      have hpt : (move φ x).toInf = movePoint φ z.1.1 := by
        rw [← hqx]
        exact hq
      have h := horth _ ⟨⟨(move φ x, u), hqx ▸ q.2.1, hu⟩, rfl⟩ hpt
      simp only [← hv1, extendZero_sub, dotInf_extendZero] at h
      rw [Fin.sum_univ_one]
      exact h
    refine Prod.ext (Prod.ext (Prod.ext hx1 rfl) (Prod.ext hv1 rfl)) ?_
    rw [← hval]
    exact congrArg f (Subtype.ext (Prod.ext hqx.symm hP))

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- The pullback along a map of heights commutes with restricting the parameters. -/
theorem graphMove_inter (φ φ' : ℝ → (Fin (l + 1) → ℝ) → ℝ) (G : Set (GraphInf F E 1 l))
    (U : Set (ExtSimplex l)) :
    graphMove φ φ' (G ∩ {z | z.1.1.2.2 ∈ U}) =
      graphMove φ φ' G ∩ {z | z.1.1.2.2 ∈ U} := by
  have hs : ∀ {z w : GraphInf F E 1 l}, w.1.1 = movePoint φ z.1.1 →
      w.1.1.2.2 = z.1.1.2.2 := fun h => by rw [h]; rfl
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hwU⟩, w₁, ⟨hw₁, -⟩, e, e₁, hv, hl, horth⟩
    have hzU : z.1.1.2.2 ∈ U := hs e ▸ hwU
    exact ⟨⟨w, hw, w₁, hw₁, e, e₁, hv, hl, fun w₂ hw₂ e₂ =>
      horth w₂ ⟨hw₂, show w₂.1.1.2.2 ∈ U from (hs e₂).symm ▸ hzU⟩ e₂⟩, hzU⟩
  · rintro ⟨⟨w, hw, w₁, hw₁, e, e₁, hv, hl, horth⟩, hzU⟩
    exact ⟨w, ⟨hw, show w.1.1.2.2 ∈ U from (hs e).symm ▸ hzU⟩,
      w₁, ⟨hw₁, show w₁.1.1.2.2 ∈ U from (hs e₁).symm ▸ hzU⟩, e, e₁, hv, hl,
      fun w₂ hw₂ e₂ => horth w₂ hw₂.1 e₂⟩

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- A regular level stays regular on the part of a graph over some of the parameters. -/
theorem IsRegularLevel.inter {G : Set (GraphInf F E 1 l)} {p : (Fin 1 → ℝ) × ExtSimplex l}
    (h : IsRegularLevel G p) (U : Set (ExtSimplex l)) :
    IsRegularLevel (G ∩ {z | z.1.1.2.2 ∈ U}) p := fun z hz hzp => by
  obtain ⟨w, hw, hwz, hne⟩ := h z hz.1 hzp
  exact ⟨w, ⟨hw, show w.1.1.2.2 ∈ U from
    (congrArg (fun y : TotalInf 1 l => y.2.2) hwz).symm ▸ hz.2⟩, hwz, hne⟩

/-- The pullback of a structured family along a map of heights with non-negative derivative,
whose degenerate values are regular levels, is a structured family. -/
theorem isStructuredFamily_graphMove (hφ : IsReparam φ φ') (hnonneg : ∀ u s, 0 ≤ φ' u s)
    {Ω Ω' : Set ((Fin 1 → ℝ) × ExtSimplex l)} {G : Set (GraphInf F E 1 l)}
    (hΩ' : ∀ p, p ∈ Ω' ↔ moveBase φ p ∈ Ω) (hG : IsStructuredFamily F E d Ω G)
    (hreg : ∀ p, φ' (p.1 0) p.2.1 = 0 → IsRegularLevel G (moveBase φ p)) :
    IsStructuredFamily F E d Ω' (graphMove φ φ' G) := by
  refine hG.of_forall_local fun U _ r M f hM hf hfG => ?_
  have hreg' : ∀ x ∈ move φ ⁻¹' M, φ' (x.2.1 0) x.2.2.1 ≠ 0 ∨ IsCutAt d M (move φ x) := by
    intro x hx
    by_cases h : φ' (x.2.1 0) x.2.2.1 = 0
    · exact .inr ((isRegularLevel_bundleGraph_iff hM.submersion f _).1
        (hfG ▸ (hreg x.2 h).inter U) _ hx rfl)
    · exact .inl h
  obtain ⟨g, hg, hgG⟩ := exists_isBundleMap_graphMove hφ hM.submersion hnonneg hf hreg'
  exact ⟨r, _, g,
    ⟨fun x hx => ⟨(hΩ' _).2 (hM.mem_domain _ hx).1, (hM.mem_domain _ hx).2⟩,
    fun K hK hKc => isCompact_preimage_move hφ hM.isCompact_inter
      (fun p hp => ⟨(hΩ' p).1 (hK hp).1, (hK hp).2⟩) hKc,
    isSubmersed_preimage_move hφ hM.submersion hreg'⟩, hg,
    hgG.trans (by rw [hfG, graphMove_inter])⟩

/-- Regular levels pull back to regular levels. -/
theorem isRegularLevel_graphMove (hφ : IsReparam φ φ') (hnonneg : ∀ u s, 0 ≤ φ' u s)
    {Ω : Set ((Fin 1 → ℝ) × ExtSimplex l)} {G : Set (GraphInf F E 1 l)}
    (hG : IsStructuredFamily F E d Ω G)
    (hreg : ∀ p, φ' (p.1 0) p.2.1 = 0 → IsRegularLevel G (moveBase φ p))
    {p : (Fin 1 → ℝ) × ExtSimplex l} (hp : IsRegularLevel G (moveBase φ p)) :
    IsRegularLevel (graphMove φ φ' G) p := by
  intro z hz hzp
  obtain ⟨U, -, hsU, r, M, f, hM, hf, hfG⟩ := hG.exists_local p.2
  have hreg' : ∀ x ∈ move φ ⁻¹' M, φ' (x.2.1 0) x.2.2.1 ≠ 0 ∨ IsCutAt d M (move φ x) := by
    intro x hx
    by_cases h : φ' (x.2.1 0) x.2.2.1 = 0
    · exact .inr ((isRegularLevel_bundleGraph_iff hM.submersion f _).1
        (hfG ▸ (hreg x.2 h).inter U) _ hx rfl)
    · exact .inl h
  obtain ⟨g, -, hgG⟩ := exists_isBundleMap_graphMove hφ hM.submersion hnonneg hf hreg'
  rw [hfG, graphMove_inter] at hgG
  have hlevel : IsRegularLevel (bundleGraph g) p := by
    rw [isRegularLevel_bundleGraph_iff (isSubmersed_preimage_move hφ hM.submersion hreg') g]
    intro x hx hxp
    exact isCutAt_preimage_move hφ ((isRegularLevel_bundleGraph_iff hM.submersion f _).1
      (hfG ▸ hp.inter U) _ hx (by rw [← hxp]; rfl))
  rw [hgG] at hlevel
  obtain ⟨w, hw, hwz, hne⟩ := hlevel z ⟨hz, show z.1.1.2.2 ∈ U from hzp ▸ hsU⟩ hzp
  exact ⟨w, hw.1, hwz, hne⟩

end CobordismProgram.LongManifold
