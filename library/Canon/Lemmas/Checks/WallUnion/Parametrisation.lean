/-
Parametrised walls of a disjoint union of defect cobordisms.
-/
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.FurtherTheory.RTDefect.Category.Unions
import Canon.Lemmas.Manifold.Orientation.ProdMap

/-!
# Parametrised walls of a disjoint union

Parametrisations of the walls of two defect cobordisms give one of the walls of their disjoint
union, which has the walls of both.

## Main results

* `Checks.WallUnion.isWallParametrisation_sumCobordism`: the walls of a disjoint union are
  parametrised by the disjoint union of the surfaces.
-/

open scoped Manifold ContDiff
open BordismB DefectTQFT DefectTQFT.RTDefect Finset StratifiedComplex FurtherTheory.RTDefect
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsWallParametrisation)

noncomputable section

universe u

namespace Checks.WallUnion

section Labels

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- Odd vertices are none of the first complex of a disjoint union. -/
theorem label_map_two_mul_eq_none {s : Finset ℕ} (hs : s.Nonempty) :
    (P.map (2 * ·)).label (s.image (2 * · + 1)) = none := by
  by_contra h
  obtain ⟨u, -, he⟩ := exists_of_mem_faces_map (mem_faces.2 (Option.isSome_iff_ne_none.2 h))
  obtain ⟨v, hv⟩ := hs
  obtain ⟨q, -, hq⟩ := mem_image.1 (he.symm ▸ mem_image_of_mem (2 * · + 1) hv)
  omega

/-- The labels of a disjoint union are those of the two complexes. -/
theorem label_union_eq_some_iff {s : Finset ℕ} {x : Σ i, L i} :
    ((P.map (2 * ·)).union (Q.map (2 * · + 1))).label s = some x ↔
      (∃ t, P.label t = some x ∧ t.image (2 * ·) = s) ∨
        ∃ t, Q.label t = some x ∧ t.image (2 * · + 1) = s := by
  have hP : Set.InjOn (fun v => 2 * v) P.vertices := injOn_two_mul _
  have hQ : Set.InjOn (fun v => 2 * v + 1) Q.vertices := injOn_two_mul_add_one _
  constructor
  · intro h
    rcases exists_label_of_union h with h | h
    · obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map (mem_faces.2 (by rw [h]; rfl))
      exact Or.inl ⟨t, by rwa [label_map_image hP (subset_vertexFinset ht)] at h, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map (mem_faces.2 (by rw [h]; rfl))
      exact Or.inr ⟨t, by rwa [label_map_image hQ (subset_vertexFinset ht)] at h, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · have hf := subset_vertexFinset (mem_faces.2 (by rw [ht]; rfl))
      change ((P.map (2 * ·)).label (t.image (2 * ·))).or _ = some x
      rw [label_map_image hP hf, ht]
      rfl
    · have hf : t ∈ Q.faces := mem_faces.2 (by rw [ht]; rfl)
      change ((P.map (2 * ·)).label (t.image (2 * · + 1))).or _ = some x
      rw [label_map_two_mul_eq_none (nonempty_of_mem_faces hf), Option.none_or,
        label_map_image hQ (subset_vertexFinset hf), ht]

/-- The signs of the top simplices of the first complex in a disjoint union. -/
theorem orient_union_two_mul {s : Finset ℕ} (hs : P.IsTop s) :
    ((P.map (2 * ·)).union (Q.map (2 * · + 1))).orient (s.image (2 * ·)) = P.orient s := by
  obtain ⟨hT, hO⟩ := orient_map_image (f := (2 * ·)) (injOn_two_mul P.vertices) hs
  refine (if_pos (mem_faces.1 hT.mem_faces)).trans ?_
  rw [hO, relabelSign_of_strictMono (fun p q (h : p < q) => by omega), mul_one]

/-- The signs of the top simplices of the second complex in a disjoint union. -/
theorem orient_union_two_mul_add_one {s : Finset ℕ} (hs : Q.IsTop s) :
    ((P.map (2 * ·)).union (Q.map (2 * · + 1))).orient (s.image (2 * · + 1)) = Q.orient s := by
  obtain ⟨hT, hO⟩ := orient_map_image (f := (2 * · + 1)) (injOn_two_mul_add_one Q.vertices) hs
  refine (if_neg ?_).trans ?_
  · rw [label_map_two_mul_eq_none (nonempty_of_mem_faces hs.mem_faces)]
    exact Bool.false_ne_true
  · rw [hO, relabelSign_of_strictMono (fun p q (h : p < q) => by omega), mul_one]

end Labels

section Thickening

variable {F G : ClosedOrientedManifold 2} {X Y : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] [IsManifold (𝓡∂ (2 + 1)) ∞ Y]

/-- Two thickenings, side by side. -/
def sumThickening (Φ : F.carrier × ℝ → X) (Ψ : G.carrier × ℝ → Y) (p : (F.sum G).carrier × ℝ) :
    X ⊕ Y :=
  Sum.map (fun x => Φ (x, p.2)) (fun y => Ψ (y, p.2)) p.1

/-- They thicken the disjoint union of the surfaces in that of the manifolds. -/
theorem isThickening_sumThickening {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
    {o' : Manifold.Orientation (𝓡∂ (2 + 1)) Y} {Φ : F.carrier × ℝ → X} {Ψ : G.carrier × ℝ → Y}
    (hΦ : IsThickening o Φ) (hΨ : IsThickening o' Ψ) :
    IsThickening (o.sum o') (sumThickening Φ Ψ) := by
  have hs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ (sumThickening Φ Ψ) := by
    have h := ((hΦ.1.comp (contMDiff_snd.prodMk contMDiff_fst)).sumMap
      (hΨ.1.comp (contMDiff_snd.prodMk contMDiff_fst))).comp
        ((Diffeomorph.prodSumDistrib (𝓡 2) 𝓘(ℝ, ℝ) F.carrier G.carrier ℝ ∞).contMDiff.comp
          (contMDiff_snd.prodMk contMDiff_fst))
    refine h.congr ?_
    rintro ⟨x | y, t⟩ <;> rfl
  refine ⟨hs, ?_, ?_⟩
  · rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (hΦ.2.1 (Sum.inl_injective h))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (hΨ.2.1 (Sum.inr_injective h))
  · have hl := Manifold.Orientation.preservesAt_id
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation) (0 : ℝ)
    rintro (x | y)
    · refine Manifold.Orientation.PreservesAt.of_comp_right (M' := (F.sum G).carrier × ℝ)
        (j := Prod.map Sum.inl id) (w := (x, 0))
        (Manifold.Orientation.PreservesAt.prodMap
          (Manifold.Orientation.preserves_inl F.orientation G.orientation x) hl
          (ContMDiff.inl.mdifferentiable one_ne_zero x) mdifferentiableAt_id)
        ((Manifold.Orientation.preservesAt_inl_comp_iff _ _ _ Φ (x, 0)).2 (hΦ.2.2 x))
        (hs.mdifferentiable (by simp) _)
        ((ContMDiff.inl.prodMap contMDiff_id).mdifferentiable one_ne_zero _)
    · refine Manifold.Orientation.PreservesAt.of_comp_right (M' := (F.sum G).carrier × ℝ)
        (j := Prod.map Sum.inr id) (w := (y, 0))
        (Manifold.Orientation.PreservesAt.prodMap
          (Manifold.Orientation.preserves_inr F.orientation G.orientation y) hl
          (ContMDiff.inr.mdifferentiable one_ne_zero y) mdifferentiableAt_id)
        ((Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ Ψ (y, 0)).2 (hΨ.2.2 y))
        (hs.mdifferentiable (by simp) _)
        ((ContMDiff.inr.prodMap contMDiff_id).mdifferentiable one_ne_zero _)

end Thickening

section Walls

variable {D : DefectData.{u} 3} {S S' T T' : DefectSurface D} {M : DefectCobordism S S'}
  {N : DefectCobordism T T'} {F G : ClosedOrientedManifold 2}

/-- **Parametrisations of the walls of two cobordisms** give one of the walls of their disjoint
union. -/
theorem isWallParametrisation_sumCobordism {Φ : F.carrier × ℝ → M.toBordismB.carrier}
    {Ψ : G.carrier × ℝ → N.toBordismB.carrier} (hΦ : IsWallParametrisation M F Φ)
    (hΨ : IsWallParametrisation N G Ψ) :
    IsWallParametrisation (sumCobordism M N) (F.sum G) (sumThickening Φ Ψ) := by
  obtain ⟨hΦ, T₁, w₁, hc₁, hi₁, hf₁, hr₁, hh₁, hs₁⟩ := hΦ
  obtain ⟨hΨ, T₂, w₂, hc₂, hi₂, hf₂, hr₂, hh₂, hs₂⟩ := hΨ
  set W : Fin (T₁.numVertices + T₂.numVertices) →
      Fin (M.triangulation.numVertices + N.triangulation.numVertices) :=
    Fin.addCases (fun i => Fin.castAdd _ (w₁ i)) fun j => Fin.natAdd _ (w₂ j) with hW
  have hW₁ : ∀ i, W (Fin.castAdd _ i) = Fin.castAdd _ (w₁ i) := fun i => by simp [hW]
  have hW₂ : ∀ j, W (Fin.natAdd _ j) = Fin.natAdd _ (w₂ j) := fun j => by simp [hW]
  set v : Fin (T₁.numVertices + T₂.numVertices) → ℕ := fun a =>
    unionVertex M.vertex N.vertex (W a) with hv
  have hv₁ : ∀ i, v (Fin.castAdd _ i) = 2 * M.vertex (w₁ i) := fun i => by simp [hv, hW₁]
  have hv₂ : ∀ j, v (Fin.natAdd _ j) = 2 * N.vertex (w₂ j) + 1 := fun j => by simp [hv, hW₂]
  have himg₁ : ∀ s : Finset (Fin T₁.numVertices), (s.map (Fin.castAddEmb _)).image v =
      (s.image fun a => M.vertex (w₁ a)).image (2 * ·) := fun s => by
    simp only [image_map_castAdd, hv₁, Finset.image_image]
    rfl
  have himg₂ : ∀ s : Finset (Fin T₂.numVertices), (s.map (Fin.natAddEmb _)).image v =
      (s.image fun a => N.vertex (w₂ a)).image (2 * · + 1) := fun s => by
    simp only [image_map_natAdd, hv₂, Finset.image_image]
    rfl
  refine ⟨isThickening_sumThickening hΦ hΨ, T₁.sum T₂, W, isOfClass_sum hc₁ hc₂, ?_, fun t => ?_,
    fun s x hx => ?_, fun y z hyz => ?_, fun a ha hta => ?_⟩
  · intro a b h
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j => exact congrArg _ (hi₁ (Fin.castAdd_injective _ _ (by rwa [hW₁, hW₁] at h)))
      | right j => exact absurd (by rwa [hW₁, hW₂] at h) (TriangulationB.castAdd_ne_natAdd _ _)
    | right i =>
      induction b using Fin.addCases with
      | left j => exact absurd (by rwa [hW₁, hW₂] at h) (TriangulationB.castAdd_ne_natAdd _ _).symm
      | right j => exact congrArg _ (hi₂ (Fin.natAdd_injective _ _ (by rwa [hW₂, hW₂] at h)))
  · constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · obtain ⟨hne, x, hx⟩ := (hf₁ s).1 hs
        exact ⟨hne.map, x, label_union_eq_some_iff.2 (Or.inl ⟨_, hx, (himg₁ s).symm⟩)⟩
      · obtain ⟨hne, x, hx⟩ := (hf₂ s).1 hs
        exact ⟨hne.map, x, label_union_eq_some_iff.2 (Or.inr ⟨_, hx, (himg₂ s).symm⟩)⟩
    · rintro ⟨hne, x, hx⟩
      rcases label_union_eq_some_iff.1 hx with ⟨r, hr, he⟩ | ⟨r, hr, he⟩
      · obtain ⟨s, -, rfl⟩ := Finset.subset_map_iff.1 (show t ⊆ univ.map (Fin.castAddEmb _) from
          fun a ha => by
            induction a using Fin.addCases with
            | left i => exact mem_map_of_mem _ (mem_univ i)
            | right j =>
              obtain ⟨q, -, hq⟩ := mem_image.1 (he.symm ▸ mem_image_of_mem v ha)
              rw [hv₂] at hq
              omega)
        have e := Finset.image_injective (fun p q (h : 2 * p = 2 * q) => by omega)
          (he.trans (himg₁ s))
        exact Or.inl ⟨s, (hf₁ s).2 ⟨Finset.map_nonempty.1 hne, x, e ▸ hr⟩, rfl⟩
      · obtain ⟨s, -, rfl⟩ := Finset.subset_map_iff.1 (show t ⊆ univ.map (Fin.natAddEmb _) from
          fun a ha => by
            induction a using Fin.addCases with
            | left i =>
              obtain ⟨q, -, hq⟩ := mem_image.1 (he.symm ▸ mem_image_of_mem v ha)
              rw [hv₁] at hq
              omega
            | right j => exact mem_map_of_mem _ (mem_univ j))
        have e := Finset.image_injective (fun p q (h : 2 * p + 1 = 2 * q + 1) => by omega)
          (he.trans (himg₂ s))
        exact Or.inr ⟨s, (hf₂ s).2 ⟨Finset.map_nonempty.1 hne, x, e ▸ hr⟩, rfl⟩
  · intro p hp
    rcases label_union_eq_some_iff.1 hx with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;>
      obtain ⟨q, hq, rfl⟩ := mem_image.1 (mem_coe.1 hp)
    · obtain ⟨i, rfl⟩ := hr₁ r x hr hq
      exact ⟨Fin.castAdd _ i, hv₁ i⟩
    · obtain ⟨j, rfl⟩ := hr₂ r x hr hq
      exact ⟨Fin.natAdd _ j, hv₂ j⟩
  · obtain ⟨y | y, rfl⟩ := (T₁.bijective_sumRealizationMap T₂).2 y
    · have hy : ∀ i, z.1 (Fin.castAdd _ (w₁ i)) = y.1 i := fun i =>
        (congrArg z.1 (hW₁ i).symm).trans ((hyz _).trans (Fin.append_left _ _ i))
      obtain ⟨z | z, rfl⟩ := (M.triangulation.bijective_sumRealizationMap N.triangulation).2 z
      · refine (congrArg (fun q => sumThickening Φ Ψ (q, 0)) (T₁.sum_toHomeomorph_inl T₂ y)).trans
          (Eq.trans (congrArg Sum.inl (hh₁ y z fun i => ?_))
            (M.triangulation.sum_toHomeomorph_inl N.triangulation z).symm)
        exact (Fin.append_left _ _ _).symm.trans (hy i)
      · obtain ⟨i, hi⟩ := exists_coord_ne_zero y
        exact absurd ((hy i).symm.trans (Fin.append_left _ _ _)) hi
    · have hy : ∀ i, z.1 (Fin.natAdd _ (w₂ i)) = y.1 i := fun i =>
        (congrArg z.1 (hW₂ i).symm).trans ((hyz _).trans (Fin.append_right _ _ i))
      obtain ⟨z | z, rfl⟩ := (M.triangulation.bijective_sumRealizationMap N.triangulation).2 z
      · obtain ⟨i, hi⟩ := exists_coord_ne_zero y
        exact absurd ((hy i).symm.trans (Fin.append_right _ _ _)) hi
      · refine (congrArg (fun q => sumThickening Φ Ψ (q, 0)) (T₁.sum_toHomeomorph_inr T₂ y)).trans
          (Eq.trans (congrArg Sum.inr (hh₂ y z fun i => ?_))
            (M.triangulation.sum_toHomeomorph_inr N.triangulation z).symm)
        exact (Fin.append_right _ _ _).symm.trans (hy i)
  · have htop : ∀ {P : StratifiedComplex D.Label 0} {m : ℕ} {c : Fin 3 → Fin m} {f : Fin m → ℕ}
        {x : D.Label 2}, StrictMono (fun j => f (c j)) →
        P.label ((univ.image c).image f) = some ⟨2, x⟩ → P.IsTop (univ.image fun j => f (c j)) :=
      fun {P m c f x} hm hx => ⟨_, by rwa [Finset.image_image] at hx, by
        rw [card_image_of_injective _ hm.injective]
        rfl⟩
    rcases hta with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩ <;> simp only at hst
    · have hmem : ∀ j, ∃ i, Fin.castAdd _ i = a j := fun j => by
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1
          (show a j ∈ s.map (Fin.castAddEmb _) from hst ▸ mem_image_of_mem a (mem_univ j))
        exact ⟨i, hi⟩
      choose b hb using hmem
      obtain rfl : a = fun j => Fin.castAdd _ (b j) := funext fun j => (hb j).symm
      have hmono : StrictMono fun j => M.vertex (w₁ (b j)) := fun i j hij => by
        have h : v (Fin.castAdd _ (b i)) < v (Fin.castAdd _ (b j)) := ha hij
        rw [hv₁, hv₁] at h
        exact Nat.lt_of_mul_lt_mul_left h
      have hbf : univ.image b ∈ T₁.faces := by
        have e : (univ.image b).map (Fin.castAddEmb T₂.numVertices) = s.map (Fin.castAddEmb _) := by
          rw [hst, Finset.map_eq_image, Finset.image_image]
          rfl
        rwa [Finset.map_injective _ e]
      obtain ⟨-, x, hx⟩ := (hf₁ _).1 hbf
      have e : (univ.image fun j => v (Fin.castAdd _ (b j))) =
          (univ.image fun j => M.vertex (w₁ (b j))).image (2 * ·) := by
        simp only [hv₁, Finset.image_image]
        rfl
      exact (congrArg (HasSimplexSign _ _ _) ((congrArg _ e).trans
        (orient_union_two_mul (htop (f := fun a => M.vertex (w₁ a)) hmono hx)))).mpr
          (hasSimplexSign_sum_inl (hs₁ b hmono hbf))
    · have hmem : ∀ j, ∃ i, Fin.natAdd _ i = a j := fun j => by
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1
          (show a j ∈ s.map (Fin.natAddEmb _) from hst ▸ mem_image_of_mem a (mem_univ j))
        exact ⟨i, hi⟩
      choose b hb using hmem
      obtain rfl : a = fun j => Fin.natAdd _ (b j) := funext fun j => (hb j).symm
      have hmono : StrictMono fun j => N.vertex (w₂ (b j)) := fun i j hij => by
        have h : v (Fin.natAdd _ (b i)) < v (Fin.natAdd _ (b j)) := ha hij
        rw [hv₂, hv₂] at h
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right h)
      have hbf : univ.image b ∈ T₂.faces := by
        have e : (univ.image b).map (Fin.natAddEmb T₁.numVertices) = s.map (Fin.natAddEmb _) := by
          rw [hst, Finset.map_eq_image, Finset.image_image]
          rfl
        rwa [Finset.map_injective _ e]
      obtain ⟨-, x, hx⟩ := (hf₂ _).1 hbf
      have e : (univ.image fun j => v (Fin.natAdd _ (b j))) =
          (univ.image fun j => N.vertex (w₂ (b j))).image (2 * · + 1) := by
        simp only [hv₂, Finset.image_image]
        rfl
      exact (congrArg (HasSimplexSign _ _ _) ((congrArg _ e).trans
        (orient_union_two_mul_add_one (htop (f := fun a => N.vertex (w₂ a)) hmono hx)))).mpr
          (hasSimplexSign_sum_inr (hs₂ b hmono hbf))

end Walls

end Checks.WallUnion

end
