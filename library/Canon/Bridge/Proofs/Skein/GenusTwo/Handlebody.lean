/-
The values of three meridians on the cores of a handlebody of genus two.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.CrossingPair
import Canon.Other.Proofs.Lemmas.Skein.EmbeddedProjection
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscTriangular
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.MeridianFamily
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionLine
import Canon.Other.Proofs.TQFT.BHMV.Representation

/-!
# Three meridians and three cores

Let the three curves of a pants decomposition bound meridian discs of the handlebodies of a
collar, and let three disjoint curves each miss one of them and cross the two others once.
Suppose that the signs of the windings of transversal flat links are equal just when their
parities of crossings with the three meridians are. Then on the vector of the empty link, on one
core and on two cores the operators of the meridians are triangular: the third value has one more
term, a multiple of the vector of the remaining core.

## Main results

* `Canon.bhmvRepresentation_mk_apply_empty`: a link acts on the empty vector as its vector;
* `Canon.bhmvRepresentation_core_ne_zero`: a core has non-zero vector;
* `Canon.exists_meridian_values`: the three values.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon.Skein.Encircling (loopEigen)

namespace Canon

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] {o : ManifoldOrientation (𝓡 2) F} {genera : List ℕ}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation o) (standardHandlebodyOrientation genera) c)
  (K : Type*) [Field K] (A : Kˣ)

omit [T2Space F] in
/-- The operator of a link carries the vector of the empty link to the vector of the link. -/
theorem bhmvRepresentation_mk_apply_empty
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)) :
    bhmvRepresentation K A hc (SkeinAlgebra.mk o K A L)
        (bhmvStateSpace.vector K A (FramedLink.emptyLink _ _)) =
      collarVector hc K A (SkeinModule.mk _ K A L) := by
  obtain ⟨a, ha⟩ := L.exists_image_subset_Ioi
  have he : (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion genera)).image = ∅ := by
    simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
  rw [isTQFTOperator_bhmvRepresentation K A hc L a _ ha (by simp [he]) (by simp [he]),
    collarVector_mk]
  refine congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic ?_)
  exact Relation.EqvGen.trans _ _ _ (.rel _ _ (FramedLink.union_comm_isotopyStep _ _ _))
    (FramedLink.empty_union _ _ rfl _)

variable {n : ℕ} (γ : Fin n → SimpleClosedCurve (𝓡 2) F)
  (hγ : Pairwise fun i j => Disjoint (γ i).range (γ j).range)

/-- Disjoint curves at one height, vertically framed. -/
private def curvesLink : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval) :=
  ⟨n, fun i => (γ i).flatBand, isFramedLinkBand_flatBand γ hγ⟩

omit [T2Space F] [CompactSpace F] in
/-- The shadow of disjoint curves consists of their points, and is transversal to a diagram that
they cross transversally. -/
private theorem curvesLink_spec :
    (curvesLink γ hγ).shadow = ⋃ i, (γ i).range ∧
      ∀ P : SimpleDiagram (𝓡 2) F, (∀ i j, (γ i).IsTransverse (P.component j)) →
        (curvesLink γ hγ).IsTransverseFlat P := by
  obtain ⟨hflat, hshadow, -⟩ := FramedLink.isFlat_of_support_eq (L := curvesLink γ hγ)
    (z := middleHeight) (k := 1) (X := ⋃ i, (γ i).range) one_pos (by
      show (⋃ i, Set.range (γ i).flatBand) = _
      rw [image_iUnion]
      exact iUnion_congr fun i => (γ i).range_flatBand)
  refine ⟨hshadow, fun P hP => ⟨hflat, fun j i s t hst => ?_⟩⟩
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
  exact (hP i j s t hst).ge

omit [T2Space F] [CompactSpace F] in
/-- The class of disjoint curves is their product. -/
private theorem mk_curvesLink :
    SkeinAlgebra.mk o K A (curvesLink γ hγ) =
      (List.ofFn fun i => SkeinAlgebra.mk o K A (γ i).flatLift).prod :=
  SkeinAlgebra.mk_eq_prod_of_isVerticallyFramed o K A (L := curvesLink γ hγ)
    (fun _ _ => ⟨1, one_pos, rfl⟩) γ
    (fun _ _ => rfl) hγ

omit hγ [T2Space F] [CompactSpace F] in
/-- No link with the signs has such crossings: the span is zero. -/
private theorem eq_zero_of_mem_crossingSpan {P : SimpleDiagram (𝓡 2) F}
    {σ : BHMVPlanar.Hole genera → ℤˣ} {Q : (Fin P.numComponents → ℕ) → Prop}
    {x : bhmvStateSpace K A genera} (hx : x ∈ crossingSpan hc K A P σ Q)
    (h : ∀ L, L.IsTransverseFlat P → collarSigns c L = σ → ¬Q (crossingNumbers P L)) : x = 0 := by
  rw [crossingSpan, show {L | L.IsTransverseFlat P ∧ collarSigns c L = σ ∧
    Q (crossingNumbers P L)} = ∅ from eq_empty_of_forall_notMem fun L hL => h L hL.1 hL.2.1 hL.2.2,
    image_empty, Submodule.span_empty] at hx
  exact (Submodule.mem_bot K).1 hx

omit hγ in
/-- A curve crossing once another that bounds a meridian disc has non-zero vector. -/
theorem bhmvRepresentation_core_ne_zero {a b : SimpleClosedCurve (𝓡 2) F}
    {d : openUnitDisc → standardHandlebodyUnion genera} (hd : IsMeridianDisc hc a d)
    (ht : b.IsTransverse a) (h1 : (b.range ∩ a.range).ncard = 1)
    (hO : (A : K) ^ 2 + (↑A⁻¹ : K) ^ 2 ≠ 0) (hA : (A : K) ^ 2 - (↑A⁻¹ : K) ^ 2 ≠ 0) :
    bhmvRepresentation K A hc (SkeinAlgebra.mk o K A b.flatLift)
      (bhmvStateSpace.vector K A (FramedLink.emptyLink _ _)) ≠ 0 := by
  intro h0
  set e := bhmvStateSpace.vector K A
    (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion genera))
  have ha := MeridianEigen.isTQFTOperator_apply_empty A hc hd
    (isTQFTOperator_bhmvRepresentation K A hc a.flatLift)
  have key := congrArg (fun x => bhmvRepresentation K A hc x e)
    (SimpleClosedCurve.qSerre_of_crossing o K A ht h1)
  simp only [map_add, map_sub, map_smul, map_mul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.mul_apply, ha, e, h0, map_zero, smul_zero, sub_zero,
    add_zero, smul_smul] at key
  exact (BHMVPlanar.vector_empty_ne_zero (R := K) A)
    ((smul_eq_zero.1 key.symm).resolve_left
      (mul_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hA)) (neg_ne_zero.2 hO)))

omit hγ in
/-- **The three values.** On the empty vector, on one core and on two cores the operators of the
three meridians act by the values of loops round no, one and two strands, but for a multiple of
the third core in the last case. -/
theorem exists_meridian_values [ConnectedSpace F] {P : SimpleDiagram (𝓡 2) F}
    (hP : P.IsPantsDecomposition)
    {d : Fin P.numComponents → openUnitDisc → standardHandlebodyUnion genera}
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i)) (e : Fin 3 ≃ Fin P.numComponents)
    {b : Fin 3 → SimpleClosedCurve (𝓡 2) F}
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hdis : ∀ k, Disjoint (P.component (e k)).range (b k).range)
    (hcross : ∀ k i, i ≠ k → (b i).IsTransverse (P.component (e k)) ∧
      ((b i).range ∩ (P.component (e k)).range).ncard = 1)
    (hpar : ∀ L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval),
      L.IsTransverseFlat P → L'.IsTransverseFlat P → (collarSigns c L = collarSigns c L' ↔
        ∀ i, Even (crossingNumbers P L i) ↔ Even (crossingNumbers P L' i)))
    (hO : (A : K) ^ 2 + (↑A⁻¹ : K) ^ 2 ≠ 0) (hA : (A : K) ^ 2 - (↑A⁻¹ : K) ^ 2 ≠ 0) :
    let ρ := fun γ : SimpleClosedCurve (𝓡 2) F =>
      bhmvRepresentation K A hc (SkeinAlgebra.mk o K A γ.flatLift)
    let v := bhmvStateSpace.vector K A (FramedLink.emptyLink _ _)
    (∀ k, ρ (P.component (e k)) v = loopEigen A 0 • v) ∧
      (∀ k i, i ≠ k → ρ (P.component (e k)) (ρ (b i) v) = loopEigen A 1 • ρ (b i) v) ∧
      ∃ κ : Fin 3 → K, ∀ k : Fin 3, ρ (P.component (e k)) (ρ (b (k + 1)) (ρ (b (k + 2)) v)) =
        loopEigen A 2 • ρ (b (k + 1)) (ρ (b (k + 2)) v) + κ k • ρ (b k) v := by
  classical
  intro ρ v
  obtain ⟨β, hβ, hβd⟩ := P.exists_bands o
  have hcore : ∀ k, ρ (b k) v ≠ 0 := fun k =>
    bhmvRepresentation_core_ne_zero hc K A (hd (e (k + 1)))
      (hcross (k + 1) k (by fin_cases k <;> simp)).1 (hcross (k + 1) k (by fin_cases k <;> simp)).2
      hO hA
  have htr : ∀ i j, (b i).IsTransverse (P.component j) := fun i j => by
    obtain ⟨k, rfl⟩ := e.surjective j
    rcases eq_or_ne i k with rfl | h
    · exact fun s t hst => absurd ⟨t, hst.symm⟩ (disjoint_left.1 (hdis i).symm ⟨s, rfl⟩)
    · exact (hcross k i h).1
  have hnum : ∀ i k, ((b i).range ∩ (P.component (e k)).range).ncard = (if i = k then 0 else 1) ∧
      ((b i).range ∩ (P.component (e k)).range).Finite := fun i k => by
    rcases eq_or_ne i k with rfl | h
    · rw [(disjoint_iff_inter_eq_empty.1 (hdis i).symm)]
      simp
    · rw [if_neg h]
      exact ⟨(hcross k i h).2, finite_of_ncard_ne_zero (by rw [(hcross k i h).2]; simp)⟩
  -- one core and two cores as flat links
  have hd₁ : ∀ i, Pairwise fun p q : Fin 1 => Disjoint (![b i] p).range (![b i] q).range :=
    fun i p q h => absurd (Subsingleton.elim p q) h
  let L₁ := fun i : Fin 3 => curvesLink ![b i] (hd₁ i)
  have hd₂ : ∀ k : Fin 3, Pairwise fun p q : Fin 2 =>
      Disjoint (![b (k + 1), b (k + 2)] p).range (![b (k + 1), b (k + 2)] q).range := fun k => by
    intro p q h
    fin_cases p <;> fin_cases q <;> simp at h <;> apply hb <;> fin_cases k <;> decide
  let L₂ := fun k : Fin 3 => curvesLink ![b (k + 1), b (k + 2)] (hd₂ k)
  have hL₁ : ∀ i, (L₁ i).IsTransverseFlat P :=
    fun i => (curvesLink_spec ![b i] (hd₁ i)).2 P fun p => by fin_cases p; exact htr i
  have hL₂ : ∀ k, (L₂ k).IsTransverseFlat P :=
    fun k => (curvesLink_spec _ (hd₂ k)).2 P fun p => by fin_cases p <;> exact htr _
  have hn₁ : ∀ i k, crossingNumbers P (L₁ i) (e k) = if i = k then 0 else 1 := fun i k => by
    rw [crossingNumbers, (curvesLink_spec ![b i] (hd₁ i)).1]
    simp only [Matrix.cons_val_fin_one, iUnion_const]
    exact (hnum i k).1
  have hn₂ : ∀ k l, crossingNumbers P (L₂ k) (e l) =
      (if k + 1 = l then 0 else 1) + if k + 2 = l then 0 else 1 := fun k l => by
    rw [crossingNumbers, (curvesLink_spec _ (hd₂ k)).1,
      show (⋃ p, (![b (k + 1), b (k + 2)] p).range) = (b (k + 1)).range ∪ (b (k + 2)).range by
        ext; simp [Fin.exists_fin_two],
      union_inter_distrib_right,
      ncard_union_eq ((hb (by fin_cases k <;> decide)).mono inter_subset_left inter_subset_left)
        (hnum _ _).2 (hnum _ _).2, (hnum _ _).1, (hnum _ _).1]
  have hv₁ : ∀ i, collarVector hc K A (SkeinModule.mk _ K A (L₁ i)) = ρ (b i) v := fun i => by
    rw [← bhmvRepresentation_mk_apply_empty hc K A, mk_curvesLink K A _ (hd₁ i)]
    simp [ρ, v]
  have hv₂ : ∀ k, collarVector hc K A (SkeinModule.mk _ K A (L₂ k)) =
      ρ (b (k + 1)) (ρ (b (k + 2)) v) := fun k => by
    rw [← bhmvRepresentation_mk_apply_empty hc K A, mk_curvesLink K A _ (hd₂ k)]
    simp [ρ, v]
  have htri : ∀ k {L}, L.IsTransverseFlat P →
      ρ (P.component (e k)) (collarVector hc K A (SkeinModule.mk _ K A L)) -
          loopEigen A (crossingNumbers P L (e k)) • collarVector hc K A (SkeinModule.mk _ K A L) ∈
        crossingSpan hc K A P (collarSigns c L) fun m => m (e k) < crossingNumbers P L (e k) ∧
          ∀ j ≠ e k, m j = crossingNumbers P L j := fun k L hL =>
    (hd (e k)).apply_sub_smul_mem_crossingSpan_of_isTransverseFlat hβ hβd
      (isTQFTOperator_bhmvRepresentation K A hc _) hL
  refine ⟨fun k => ?_, fun k i hik => ?_, ?_⟩
  · rw [show loopEigen A 0 = -((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2) by rw [loopEigen]; ring]
    exact MeridianEigen.isTQFTOperator_apply_empty A hc (hd _)
      (isTQFTOperator_bhmvRepresentation K A hc _)
  · have h := htri k (hL₁ i)
    rw [hn₁, if_neg hik, hv₁] at h
    refine sub_eq_zero.1 (eq_zero_of_mem_crossingSpan hc K A h fun L hL hσ hQ => ?_)
    have := (hpar L _ hL (hL₁ i)).1 hσ (e k)
    rw [Nat.lt_one_iff.1 hQ.1, hn₁, if_neg hik] at this
    simp at this
  · suffices h : ∀ k : Fin 3, ∃ x : K, ρ (P.component (e k)) (ρ (b (k + 1)) (ρ (b (k + 2)) v)) -
        loopEigen A 2 • ρ (b (k + 1)) (ρ (b (k + 2)) v) = x • ρ (b k) v by
      choose x hx using h
      exact ⟨x, fun k => by rw [← hx k, add_sub_cancel]⟩
    intro k
    have hk1 : k + 1 ≠ k := by fin_cases k <;> simp
    have hk2 : k + 2 ≠ k := by fin_cases k <;> simp
    have hσk : collarSigns c (L₁ k) = collarSigns c (L₂ k) :=
      (hpar _ _ (hL₁ k) (hL₂ k)).2 fun j => by
        obtain ⟨l, rfl⟩ := e.surjective j
        rw [hn₁, hn₂]
        fin_cases k <;> fin_cases l <;> simp
    obtain ⟨w, hw⟩ := hP.exists_vector_span_of_one_lt hc
      (by rw [← Fintype.card_fin P.numComponents, ← Fintype.card_congr e]; simp) hd
      (show -(A : K) ^ 2 - (↑A⁻¹ : K) ^ 2 ≠ 0 from fun h => hO (by linear_combination -h))
      (crossingNumbers P (L₁ k)) (collarSigns c (L₁ k))
    have hline : ∀ L, L.IsTransverseFlat P → collarSigns c L = collarSigns c (L₁ k) →
        crossingNumbers P L = crossingNumbers P (L₁ k) →
        collarVector hc K A (SkeinModule.mk _ K A L) ∈ K ∙ w := fun L hL hσ hm => by
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hw L hL hσ hm)
      rw [eq_zero_of_mem_crossingSpan hc K A hz fun M hM hσM hlt => ?_, add_zero] at hyz
      · exact hyz ▸ hy
      obtain ⟨hle, j, hj⟩ := Pi.lt_def.1 hlt
      obtain ⟨l, rfl⟩ := e.surjective j
      have hpl := (hpar M _ hM (hL₁ k)).1 hσM (e l)
      rw [hn₁] at hj hpl
      split_ifs at hj hpl
      · omega
      · rw [Nat.lt_one_iff.1 hj] at hpl
        simp at hpl
    have hX := htri k (hL₂ k)
    rw [hn₂, if_neg hk1, if_neg hk2, hv₂] at hX
    obtain ⟨x, hx⟩ : ∃ x : K, x • w = ρ (P.component (e k)) (ρ (b (k + 1)) (ρ (b (k + 2)) v)) -
        loopEigen A 2 • ρ (b (k + 1)) (ρ (b (k + 2)) v) := by
      refine Submodule.mem_span_singleton.1 (Submodule.span_le.2 ?_ hX)
      rintro _ ⟨L, ⟨hL, hσ, hlt, hother⟩, rfl⟩
      refine hline L hL (hσ.trans hσk.symm) (funext fun j => ?_)
      obtain ⟨l, rfl⟩ := e.surjective j
      rw [hn₁]
      rcases eq_or_ne k l with rfl | hl
      · have hpl := (hpar L _ hL (hL₂ k)).1 hσ (e k)
        rw [hn₂, if_neg hk1, if_neg hk2] at hpl
        rw [if_pos rfl]
        obtain ⟨r, hr⟩ := hpl.2 even_two
        omega
      · rw [if_neg hl, hother _ (e.injective.ne hl.symm), hn₂]
        fin_cases k <;> fin_cases l <;> simp at hl ⊢
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1 (hline _ (hL₁ k) rfl rfl)
    rw [hv₁] at hy
    have hy0 : y ≠ 0 := fun h => hcore k (by rw [← hy, h, zero_smul])
    exact ⟨x / y, by rw [← hy, smul_smul, div_mul_cancel₀ _ hy0, hx]⟩

end Canon

end
