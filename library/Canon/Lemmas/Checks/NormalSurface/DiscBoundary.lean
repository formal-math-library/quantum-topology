/-
Normal discs as discs whose boundary consists of normal arcs.
-/
import Canon.Lemmas.NormalSurface.Skeleton.FaceIsotopy
import Canon.Lemmas.NormalSurface.Gluing.PieceTypes
import Canon.Lemmas.NormalSurface.Skeleton.Trace
import Canon.Lemmas.SkeinStructure.Guts.DiscChords

/-!
# Normal discs by their boundary

Lackenby (Definitions 5.1 and 5.2) calls a properly embedded disc of the tetrahedron a triangle if
its boundary is three normal arcs and a square if it is four; an arc properly embedded in a face is
normal if its ends are inner points of different edges.  The library takes the zero sets of affine
functions up to homeomorphisms that preserve the faces.  Both describe the same sets, where the arcs
lie in different faces and the disc, as always in the source, is tame: it cuts the tetrahedron
into two balls.

## Main definitions

* `Checks.NormalDisc.IsNormalArc`: the normal arcs in a face.
* `Checks.NormalDisc.IsProperDisc`: the discs that cut the tetrahedron into two balls.
* `Checks.NormalDisc.HasNormalArcs n`: the boundary is `n` normal arcs.

## Main results

* `Checks.NormalDisc.isTriangle_iff`, `Checks.NormalDisc.isSquare_iff`: the discs that cut off one
  vertex are the triangles, those that separate two from two the squares.
* `Checks.NormalDisc.isNormalDisc_iff`: normal discs are the triangles and the squares.
-/

open Set Metric Topology NormalSurface
open scoped unitInterval

namespace Checks.NormalDisc

variable {a b : Fin 4} {A : Set (stdSimplex ℝ (Fin 4))}

/-- `A` is a normal arc of the face opposite the vertex `a`: an arc that is properly embedded in
the face and has its ends in the interior of two different edges. -/
def IsNormalArc (a : Fin 4) (A : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ γ : C(I, stdSimplex ℝ (Fin 4)), Function.Injective γ ∧ range γ = A ∧
    (∀ s, s ≠ 0 → s ≠ 1 → ∀ i, (γ s : Fin 4 → ℝ) i = 0 ↔ i = a) ∧
    ∃ b c, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ (∀ i, (γ 0 : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = b) ∧
      ∀ i, (γ 1 : Fin 4 → ℝ) i = 0 ↔ i = a ∨ i = c

/-- A normal arc lies in its face. -/
theorem IsNormalArc.subset_faceSet (h : IsNormalArc a A) : A ⊆ faceSet a := by
  obtain ⟨γ, -, rfl, hin, b, c, -, -, -, h0, h1⟩ := h
  rintro _ ⟨s, rfl⟩
  by_cases hs0 : s = 0
  · exact hs0 ▸ (h0 a).2 (Or.inl rfl)
  by_cases hs1 : s = 1
  · exact hs1 ▸ (h1 a).2 (Or.inl rfl)
  exact (hin s hs0 hs1 a).2 rfl

/-- A normal arc cuts its face into two discs. -/
theorem IsNormalArc.isGoodCut (h : IsNormalArc a A) :
    BallCut.IsGoodCut ℂ ℝ (Subtype.val ⁻¹' faceBoundary a)
      (Subtype.val ⁻¹' A : Set (faceSet a)) := by
  have hsub := h.subset_faceSet
  obtain ⟨γ, hγ, rfl, hin, b, c, hba, hca, -, h0, h1⟩ := h
  obtain ⟨e, he⟩ := isBallPair_face a
  let Θ : faceSet a ≃ₜ closedBall (0 : ℂ) 1 := (Homeomorph.Set.univ _).symm.trans e
  have hΘ : ∀ x : faceSet a, (x : stdSimplex ℝ (Fin 4)) ∈ faceBoundary a ↔ ‖(Θ x : ℂ)‖ = 1 :=
    fun x => he ⟨x, trivial⟩
  let δ : C(I, faceSet a) := ⟨fun s => ⟨γ s, hsub (mem_range_self s)⟩, by fun_prop⟩
  let α : C(I, closedBall (0 : ℂ) 1) := (Θ : C(faceSet a, closedBall (0 : ℂ) 1)).comp δ
  have hα : IsEmbedding α := (α.continuous.isClosedEmbedding
    (Θ.injective.comp fun s t hst => hγ (congrArg Subtype.val hst))).isEmbedding
  have hrim : ∀ s, ‖(α s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1 := fun s => by
    refine (hΘ (δ s)).symm.trans ⟨?_, ?_⟩
    · rintro ⟨-, i, hia, hi⟩
      by_contra hs
      push Not at hs
      exact hia ((hin s hs.1 hs.2 i).1 hi)
    · rintro (rfl | rfl)
      · exact ⟨(h0 a).2 (Or.inl rfl), b, hba, (h0 b).2 (Or.inr rfl)⟩
      · exact ⟨(h1 a).2 (Or.inl rfl), c, hca, (h1 c).2 (Or.inr rfl)⟩
  have h := (SkeinStructure.Guts.isGoodCut_arc α hα hrim).image Θ.symm
    (S' := Subtype.val ⁻¹' faceBoundary a) (by
      rw [Θ.image_symm]
      ext x
      exact (hΘ x).symm)
  convert h using 1
  rw [Θ.image_symm]
  ext x
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, congrArg Θ (Subtype.ext hs)⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, congrArg Subtype.val (Θ.injective hs)⟩

/-- A normal arc cuts off the common end of the two edges that it joins. -/
theorem IsNormalArc.exists_isCornerArc (h : IsNormalArc a A) : ∃ b, IsCornerArc a b A := by
  classical
  have hcut := h.isGoodCut
  have hsub := h.subset_faceSet
  obtain ⟨γ, hγ, rfl, hin, b, c, hba, hca, hbc, h0, h1⟩ := h
  obtain ⟨v, hva, hvb, hvc, huniv⟩ := (by decide : ∀ a b c : Fin 4, b ≠ a → c ≠ a → b ≠ c →
    ∃ v, v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ ∀ i, i = a ∨ i = b ∨ i = c ∨ i = v) a b c hba hca hbc
  have hpe : γ 0 ∈ edgeOf v c := fun i hiv hic => (h0 i).2 (by have := huniv i; tauto)
  have hqe : γ 1 ∈ edgeOf v b := fun i hiv hib => (h1 i).2 (by have := huniv i; tauto)
  have hpos : ∀ {x : stdSimplex ℝ (Fin 4)} {i : Fin 4}, (x : Fin 4 → ℝ) i ≠ 0 →
      0 < (x : Fin 4 → ℝ) i := fun h => (coord_nonneg _ _).lt_of_ne h.symm
  have hpv := hpos (x := γ 0) (i := v) fun h => by have := (h0 v).1 h; tauto
  have hpc := hpos (x := γ 0) (i := c) fun h => by have := (h0 c).1 h; tauto
  have hqv := hpos (x := γ 1) (i := v) fun h => by have := (h1 v).1 h; tauto
  have hqb := hpos (x := γ 1) (i := b) fun h => by have := (h1 b).1 h; tauto
  -- the straight segment with the same ends
  let k : Fin 4 → ℝ := fun i => if i = v then -1 else if i = c then
    (γ 0 : Fin 4 → ℝ) v / (γ 0 : Fin 4 → ℝ) c else (γ 1 : Fin 4 → ℝ) v / (γ 1 : Fin 4 → ℝ) b
  have hkv : k v = -1 := if_pos rfl
  have hkc : k c = (γ 0 : Fin 4 → ℝ) v / (γ 0 : Fin 4 → ℝ) c := by simp [k, hvc.symm]
  have hkb : k b = (γ 1 : Fin 4 → ℝ) v / (γ 1 : Fin 4 → ℝ) b := by simp [k, hvb.symm, hbc]
  have hkpos : ∀ i, i ≠ a → i ≠ v → 0 < k i := fun i hia hiv => by
    have := div_pos hpv hpc
    have := div_pos hqv hqb
    simp only [k, if_neg hiv]
    split_ifs <;> assumption
  have hA₀ : IsCornerArc a v (faceSet a ∩ {x | affineValue k x = 0}) :=
    ⟨hva, id, k, isFacePreserving_refl.isFaceMap a, by rw [hkv]; norm_num, hkpos, by simp⟩
  have hval : ∀ {x : stdSimplex ℝ (Fin 4)} {i : Fin 4}, v ≠ i → x ∈ edgeOf v i →
      0 < (x : Fin 4 → ℝ) i → k i = (x : Fin 4 → ℝ) v / (x : Fin 4 → ℝ) i → affineValue k x = 0 :=
    fun {x i} hvi hx hxi hki => by
      have hs := add_eq_one_of_mem_edgeOf hvi hx
      have he := affineValue_edgePoint k v i _ (coord_nonneg x v) (coord_le_one x v)
      rw [← eq_edgePoint_of_mem hvi hx, hkv, hki] at he
      rw [he, show 1 - (x : Fin 4 → ℝ) v = (x : Fin 4 → ℝ) i by linarith]
      field_simp
      ring
  have hp : γ 0 ∈ faceSet a ∩ {x | affineValue k x = 0} :=
    ⟨(h0 a).2 (Or.inl rfl), hval hvc hpe hpc hkc⟩
  have hq : γ 1 ∈ faceSet a ∩ {x | affineValue k x = 0} :=
    ⟨(h1 a).2 (Or.inl rfl), hval hvb hqe hqb hkb⟩
  have hbd : faceSet a ∩ {x | affineValue k x = 0} ∩ faceBoundary a = {γ 0, γ 1} := by
    refine Subset.antisymm (fun x hx => ?_) (pair_subset
      ⟨hp, edgeOf_subset_faceBoundary hva hca hpe⟩ ⟨hq, edgeOf_subset_faceBoundary hva hba hqe⟩)
    obtain ⟨d, hda, hdv, hxd⟩ := hA₀.exists_edge_of_mem hx.1 hx.2
    rcases huniv d with rfl | rfl | rfl | rfl
    · exact absurd rfl hda
    · exact Or.inr ((hA₀.existsUnique_end hba hvb.symm).unique ⟨hx.1, hxd⟩ ⟨hq, hqe⟩)
    · exact Or.inl ((hA₀.existsUnique_end hca hvc.symm).unique ⟨hx.1, hxd⟩ ⟨hp, hpe⟩)
    · exact absurd rfl hdv
  have hbd' : range γ ∩ faceBoundary a = {γ 0, γ 1} := by
    refine Subset.antisymm ?_ (pair_subset ⟨⟨0, rfl⟩, edgeOf_subset_faceBoundary hva hca hpe⟩
      ⟨⟨1, rfl⟩, edgeOf_subset_faceBoundary hva hba hqe⟩)
    rintro _ ⟨⟨s, rfl⟩, -, i, hia, hi⟩
    by_cases hs0 : s = 0
    · exact Or.inl (congrArg γ hs0)
    by_cases hs1 : s = 1
    · exact Or.inr (congrArg γ hs1)
    exact absurd ((hin s hs0 hs1 i).1 hi) hia
  -- a map of the face that fixes its sides carries the segment onto the arc
  have hpre : ∀ Z : Set (stdSimplex ℝ (Fin 4)),
      (Subtype.val ⁻¹' Z ∩ Subtype.val ⁻¹' faceBoundary a : Set (faceSet a)) =
        Subtype.val ⁻¹' (Z ∩ faceBoundary a) := fun _ => rfl
  obtain ⟨_, _, hc₀, -, -⟩ := hA₀.isGoodCut
  obtain ⟨_, _, hc, -, -⟩ := hcut
  obtain ⟨g, hg, hgA⟩ := BallCut.exists_homeomorph_image_eq (n := 1) (isBallPair_face a)
    (D := fun _ => Subtype.val ⁻¹' (faceSet a ∩ {x | affineValue k x = 0}))
    (D' := fun _ => Subtype.val ⁻¹' range γ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => ⟨_, _, hc₀⟩)
    (fun _ => ⟨_, _, hc⟩) (fun i j hij => absurd (Subsingleton.elim i j) hij) (g := id)
    continuousOn_id (bijOn_id _) (fun _ => by rw [image_id, hpre, hpre, hbd, hbd'])
  let ψ : stdSimplex ℝ (Fin 4) → stdSimplex ℝ (Fin 4) := fun x =>
    if hx : x ∈ faceSet a then g ⟨x, hx⟩ else x
  have hψ : ∀ x : faceSet a, ψ x = g x := fun x => dif_pos x.2
  have hψb : ∀ x ∈ faceBoundary a, ψ x = x := fun x hx =>
    (hψ ⟨x, hx.1⟩).trans (congrArg Subtype.val (hg (x := ⟨x, hx.1⟩) hx))
  refine ⟨v, hva, ψ, k, isFaceMap_of_bijective ?_ ⟨fun x hx => ?_, fun x hx y hy hxy => ?_,
    fun y hy => ?_⟩ (fun x hx => ⟨x, hx, hψb x hx⟩) fun x hx i => by rw [hψb x hx], ?_, hkpos, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp g.continuous).congr fun x => (hψ x).symm
  · rw [hψ ⟨x, hx⟩]
    exact (g _).2
  · rw [hψ ⟨x, hx⟩, hψ ⟨y, hy⟩] at hxy
    exact congrArg Subtype.val (g.injective (Subtype.ext hxy))
  · exact ⟨g.symm ⟨y, hy⟩, (g.symm ⟨y, hy⟩).2, by rw [hψ, g.apply_symm_apply]⟩
  · rw [hkv]
    norm_num
  · have h := congrArg (Subtype.val '' ·) (hgA 0)
    simp only [image_image, Subtype.image_preimage_coe] at h
    rw [inter_eq_self_of_subset_right hsub] at h
    rw [← h]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hψ x⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx.1⟩, hx, (hψ ⟨x, hx.1⟩).symm⟩

/-- A circle without a point is connected. -/
theorem isPreconnected_circle_diff {w : ℂ} (hw : ‖w‖ = 1) :
    IsPreconnected {z : ℂ | ‖z‖ = 1 ∧ z ≠ w} := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw.symm ▸ one_ne_zero)
  have h : {z : ℂ | ‖z‖ = 1 ∧ z ≠ w} =
      (fun t : ℝ => w * Complex.exp (t * Complex.I)) '' Ioo 0 (2 * Real.pi) := by
    ext z
    constructor
    · rintro ⟨hz, hzw⟩
      have hn : ‖z / w‖ = 1 := by rw [norm_div, hz, hw, div_one]
      have he : w * Complex.exp ((z / w).arg * Complex.I) = z := by
        have := Complex.norm_mul_exp_arg_mul_I (z / w)
        rw [hn, Complex.ofReal_one, one_mul] at this
        rw [this, mul_div_cancel₀ _ hw0]
      rcases lt_trichotomy 0 (z / w).arg with h | h | h
      · exact ⟨_, ⟨h, by linarith [Complex.arg_le_pi (z / w), Real.pi_pos]⟩, he⟩
      · exact absurd (by rw [← he, ← h]; simp) hzw
      · refine ⟨(z / w).arg + 2 * Real.pi,
          ⟨by linarith [Complex.neg_pi_lt_arg (z / w), Real.pi_pos], by linarith⟩, ?_⟩
        dsimp only
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, he]
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨by rw [norm_mul, hw, Complex.norm_exp_ofReal_mul_I, one_mul], fun h => ?_⟩
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (mul_left_cancel₀ hw0 (h.trans (mul_one w).symm))
      have hn' : t = n * (2 * Real.pi) := by
        have := mul_right_cancel₀ Complex.I_ne_zero (hn.trans (mul_assoc _ _ _).symm)
        exact_mod_cast this
      have h0 : (0 : ℝ) < n := by
        by_contra hle
        nlinarith [Real.pi_pos]
      have h1 : (n : ℝ) < 1 := by
        by_contra hle
        nlinarith [Real.pi_pos]
      have h0' : 0 < n := by exact_mod_cast h0
      have h1' : n < 1 := by exact_mod_cast h1
      omega
  rw [h]
  exact isPreconnected_Ioo.image _ (by fun_prop)

/-- The boundary of a disc without a point is connected. -/
theorem isPreconnected_boundary_diff {X : Type*} [TopologicalSpace X] {D S : Set X}
    (hD : BallCut.IsBallPair ℂ D S) {x : X} (hx : x ∈ D ∩ S) : IsPreconnected ((D ∩ S) \ {x}) := by
  obtain ⟨e, he⟩ := hD
  let w : ℂ := e ⟨x, hx.1⟩
  have hw : ‖w‖ = 1 := (he ⟨x, hx.1⟩).1 hx.2
  have h := isPreconnected_circle_diff hw
  have hc : IsPreconnected
      (Subtype.val ⁻¹' {z : ℂ | ‖z‖ = 1 ∧ z ≠ w} : Set (closedBall (0 : ℂ) 1)) := by
    refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rwa [Subtype.image_preimage_coe, inter_eq_self_of_subset_right]
    exact fun z hz => mem_closedBall_zero_iff.2 hz.1.le
  have h2 := (hc.image e.symm e.symm.continuous.continuousOn).image Subtype.val
    continuous_subtype_val.continuousOn
  convert h2 using 1
  ext y
  constructor
  · rintro ⟨⟨hyD, hyS⟩, hyx⟩
    refine ⟨⟨y, hyD⟩, ⟨e ⟨y, hyD⟩, ⟨(he ⟨y, hyD⟩).1 hyS, fun h => hyx ?_⟩,
      e.symm_apply_apply _⟩, rfl⟩
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · rintro ⟨_, ⟨z, ⟨hz, hzw⟩, rfl⟩, rfl⟩
    refine ⟨⟨(e.symm z).2, (he _).2 (by rw [e.apply_symm_apply]; exact hz)⟩, fun h => hzw ?_⟩
    rw [mem_singleton_iff] at h
    have : e.symm z = ⟨x, hx.1⟩ := Subtype.ext h
    exact congrArg Subtype.val ((e.symm_apply_eq).1 this)

variable {D : Set (stdSimplex ℝ (Fin 4))} {F : Finset (Fin 4)}
  {𝒜 : Fin 4 → Set (stdSimplex ℝ (Fin 4))} {P : Finset (Fin 4)}

/-- When the boundary of a disc is made of normal arcs in different faces, an end of an arc is an
end of the arc in the other face at its edge. -/
theorem mem_of_end (hD : BallCut.IsBallPair ℂ D simplexBoundary) (hA : ∀ a ∈ F, IsNormalArc a (𝒜 a))
    (hu : D ∩ simplexBoundary = ⋃ a ∈ F, 𝒜 a) (ha : a ∈ F) {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ 𝒜 a) (hba : b ≠ a) (hb : (x : Fin 4 → ℝ) b = 0) : b ∈ F ∧ x ∈ 𝒜 b := by
  by_contra hcon
  obtain ⟨γ, hγ, hr, hin, c₀, c₁, -, -, -, h0, h1⟩ := hA a ha
  obtain ⟨s, rfl⟩ : x ∈ range γ := hr.symm ▸ hx
  -- the point lies on no other arc
  have hs : s = 0 ∨ s = 1 := by
    by_contra h
    push Not at h
    exact hba ((hin s h.1 h.2 b).1 hb)
  have hzero : ∀ c, c ≠ a → (γ s : Fin 4 → ℝ) c = 0 → c = b := fun c hca hc => by
    rcases hs with rfl | rfl
    · exact (((h0 c).1 hc).resolve_left hca).trans (((h0 b).1 hb).resolve_left hba).symm
    · exact (((h1 c).1 hc).resolve_left hca).trans (((h1 b).1 hb).resolve_left hba).symm
  have hother : ∀ c ∈ F, c ≠ a → γ s ∉ 𝒜 c := fun c hc hca h =>
    hcon (hzero c hca ((hA c hc).subset_faceSet h) ▸ ⟨hc, h⟩)
  -- its half of the arc and the rest of the boundary
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨J, K, e, hJ, hK, hJK, hm, hsJ, heK, he, hes⟩ : ∃ (J K : Set I) (e : I), IsClosed J ∧
      IsClosed K ∧ J ∪ K = univ ∧ J ∩ K = {m} ∧ s ∈ J ∧ e ∉ J ∧ (e = 0 ∨ e = 1) ∧
        ∀ t ∈ J, t = 0 ∨ t = 1 → t = s := by
    have hm0 : (0 : I) < m := Subtype.mk_lt_mk.2 (by norm_num)
    have hm1 : m < (1 : I) := Subtype.mk_lt_mk.2 (by norm_num)
    rcases hs with rfl | rfl
    · refine ⟨Iic m, Ici m, 1, isClosed_Iic, isClosed_Ici, Iic_union_Ici, ?_, hm0.le, hm1.not_ge,
        Or.inr rfl, fun t ht h => h.resolve_right fun h1 => hm1.not_ge (h1 ▸ ht)⟩
      rw [inter_comm, Ici_inter_Iic, Icc_self]
    · refine ⟨Ici m, Iic m, 0, isClosed_Ici, isClosed_Iic, ?_, ?_, hm1.le, hm0.not_ge,
        Or.inl rfl, fun t ht h => h.resolve_left fun h1 => hm0.not_ge (h1 ▸ ht)⟩
      · rw [union_comm, Iic_union_Ici]
      · rw [Ici_inter_Iic, Icc_self]
  have hsub : range γ ⊆ D ∩ simplexBoundary := by
    rw [hu, hr]
    exact subset_biUnion_of_mem (u := 𝒜) ha
  have hmJ : m ∈ J := (hm.symm.subset rfl).1
  have hms : m ≠ 0 ∧ m ≠ 1 := ⟨fun h => by simpa [m] using congrArg Subtype.val h,
    fun h => by simpa [m] using congrArg Subtype.val h⟩
  have hend : ∀ {t : I}, t = 0 ∨ t = 1 → γ t ∈ (D ∩ simplexBoundary) \ {γ m} := fun {t} ht =>
    ⟨hsub (mem_range_self t), fun h => by
      rw [mem_singleton_iff, hγ.eq_iff] at h
      exact ht.elim (fun h0 => hms.1 (h.symm.trans h0)) fun h1 => hms.2 (h.symm.trans h1)⟩
  have hconn := isPreconnected_boundary_diff hD (hsub (mem_range_self m))
  rw [isPreconnected_iff_subset_of_disjoint_closed] at hconn
  have hclosed : ∀ {L : Set I}, IsClosed L → IsClosed (γ '' L) := fun hL =>
    (hL.isCompact.image γ.continuous).isClosed
  have hrest : IsClosed (⋃ c ∈ F.erase a, 𝒜 c) := by
    refine (F.erase a).finite_toSet.isClosed_biUnion fun c hc => ?_
    obtain ⟨δ, -, hδ, -⟩ := hA c (Finset.mem_of_mem_erase hc)
    exact hδ ▸ (isCompact_range δ.continuous).isClosed
  have hcover : (D ∩ simplexBoundary) \ {γ m} ⊆ γ '' J ∪ (γ '' K ∪ ⋃ c ∈ F.erase a, 𝒜 c) := by
    rintro y ⟨hy, -⟩
    rw [hu] at hy
    obtain ⟨c, hc, hcy⟩ := mem_iUnion₂.1 hy
    by_cases hca : c = a
    · subst hca
      obtain ⟨t, rfl⟩ := hr.symm.subset hcy
      rcases hJK.symm.subset (mem_univ t) with h | h
      exacts [Or.inl ⟨t, h, rfl⟩, Or.inr (Or.inl ⟨t, h, rfl⟩)]
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨c, Finset.mem_erase.2 ⟨hca, hc⟩, hcy⟩))
  have hdisj : ((D ∩ simplexBoundary) \ {γ m}) ∩ (γ '' J ∩ (γ '' K ∪ ⋃ c ∈ F.erase a, 𝒜 c)) =
      ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨-, hym⟩, ⟨t, ht, rfl⟩, ⟨t', ht', h⟩ | h⟩
    · exact hym (congrArg γ (hm.subset ⟨ht, hγ h ▸ ht'⟩))
    · obtain ⟨c, hc, hct⟩ := mem_iUnion₂.1 h
      have hca := Finset.ne_of_mem_erase hc
      have hcF := Finset.mem_of_mem_erase hc
      have ht01 : t = 0 ∨ t = 1 := by
        by_contra h'
        push Not at h'
        exact hca ((hin t h'.1 h'.2 c).1 ((hA c hcF).subset_faceSet hct))
      exact hother c hcF hca (hes t ht ht01 ▸ hct)
  rcases hconn _ _ (hclosed hJ) ((hclosed hK).union hrest) hcover hdisj with h | h
  · obtain ⟨t, ht, hte⟩ := h (hend he)
    exact heK (hγ hte ▸ ht)
  · rcases h (hend hs) with ⟨t, ht, hts⟩ | h
    · exact (hend hs).2 (congrArg γ (hm.subset ⟨hsJ, hγ hts ▸ ht⟩))
    · obtain ⟨c, hc, hcs⟩ := mem_iUnion₂.1 h
      exact hother c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc) hcs

/-- An arc that cuts off a corner of a face is a normal arc. -/
theorem isNormalArc_of_isCornerArc (h : IsCornerArc a b A) : IsNormalArc a A := by
  obtain ⟨_, _, hcut, -, -⟩ := h.isGoodCut
  obtain ⟨e, he⟩ := hcut.disc
  have hsub := h.subset_faceSet
  have hmem : ∀ s : I, (2 * (s : ℝ) - 1) ∈ closedBall (0 : ℝ) 1 := fun s => by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [s.2.1, s.2.2]
  let γ : C(I, stdSimplex ℝ (Fin 4)) :=
    ⟨fun s => (e.symm ⟨2 * (s : ℝ) - 1, hmem s⟩).1.1, by fun_prop⟩
  have hγ : Function.Injective γ := fun s t hst => by
    have := congrArg Subtype.val (e.symm.injective (Subtype.ext (Subtype.ext hst)))
    exact Subtype.ext (by linarith)
  have hr : range γ = A := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact (e.symm ⟨2 * (s : ℝ) - 1, hmem s⟩).2
    · intro hx
      have hz := abs_le.1 (mem_closedBall_zero_iff.1 (e ⟨⟨x, hsub hx⟩, hx⟩).2)
      refine ⟨⟨((e ⟨⟨x, hsub hx⟩, hx⟩ : ℝ) + 1) / 2, by linarith, by linarith⟩, ?_⟩
      have : (⟨2 * (((e ⟨⟨x, hsub hx⟩, hx⟩ : ℝ) + 1) / 2) - 1, hmem ⟨_, by linarith, by linarith⟩⟩ :
          closedBall (0 : ℝ) 1) = e ⟨⟨x, hsub hx⟩, hx⟩ := Subtype.ext (by dsimp only; ring)
      show (e.symm _).1.1 = x
      rw [this, e.symm_apply_apply]
  have hA : ∀ s, γ s ∈ A := fun s => hr.subset (mem_range_self s)
  have hbd : ∀ s, γ s ∈ faceBoundary a ↔ s = 0 ∨ s = 1 := fun s => by
    refine (he (e.symm ⟨2 * (s : ℝ) - 1, hmem s⟩)).trans ?_
    rw [e.apply_symm_apply, Real.norm_eq_abs, abs_eq zero_le_one, or_comm]
    refine or_congr ⟨fun h => Subtype.ext ?_, ?_⟩ ⟨fun h => Subtype.ext ?_, ?_⟩
    · exact (by linarith : (s : ℝ) = 0)
    · rintro rfl
      norm_num
    · exact (by linarith : (s : ℝ) = 1)
    · rintro rfl
      norm_num
  obtain ⟨c, hca, hcb, h0⟩ := h.exists_edge_of_mem (hA 0) ((hbd 0).2 (Or.inl rfl))
  obtain ⟨d, hda, hdb, h1⟩ := h.exists_edge_of_mem (hA 1) ((hbd 1).2 (Or.inr rfl))
  have h01 : γ 0 ≠ γ 1 := fun h => zero_ne_one (hγ h)
  have hcd : c ≠ d := by
    rintro rfl
    exact h01 ((h.existsUnique_end hca hcb).unique ⟨hA 0, h0⟩ ⟨hA 1, h1⟩)
  have huniv := (by decide : ∀ a b c d : Fin 4, b ≠ a → c ≠ a → d ≠ a → c ≠ b → d ≠ b → c ≠ d →
    ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d) a b c d h.1 hca hda hcb hdb hcd
  refine ⟨γ, hγ, hr, fun s hs0 hs1 i => ⟨fun hi => ?_, fun hi => hi ▸ hsub (hA s)⟩, d, c, hda, hca,
    hcd.symm, fun i => ⟨fun hi => ?_, ?_⟩, fun i => ⟨fun hi => ?_, ?_⟩⟩
  · by_contra hia
    exact ((hbd s).1 ⟨hsub (hA s), i, hia, hi⟩).elim hs0 hs1
  · rcases huniv i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · refine absurd (fun j hjc hjd => ?_) (h.notMem_edgeOf hcb hdb (hA 0))
      rcases huniv j with rfl | rfl | rfl | rfl
      exacts [hsub (hA 0), hi, absurd rfl hjc, absurd rfl hjd]
    · refine absurd ((h.existsUnique_end hda hdb).unique ⟨hA 0, fun j hjb hjd => ?_⟩ ⟨hA 1, h1⟩) h01
      rcases huniv j with rfl | rfl | rfl | rfl
      exacts [hsub (hA 0), absurd rfl hjb, hi, absurd rfl hjd]
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    exacts [hsub (hA 0), h0 _ hdb hcd.symm]
  · rcases huniv i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · refine absurd (fun j hjc hjd => ?_) (h.notMem_edgeOf hcb hdb (hA 1))
      rcases huniv j with rfl | rfl | rfl | rfl
      exacts [hsub (hA 1), hi, absurd rfl hjc, absurd rfl hjd]
    · exact Or.inr rfl
    · refine absurd ((h.existsUnique_end hca hcb).unique ⟨hA 0, h0⟩ ⟨hA 1, fun j hjb hjc => ?_⟩) h01
      rcases huniv j with rfl | rfl | rfl | rfl
      exacts [hsub (hA 1), absurd rfl hjb, absurd rfl hjc, hi]
  · rintro (rfl | rfl)
    exacts [hsub (hA 1), h1 _ hcb hcd]

/-- A disc between `P` and the other vertices meets a face in an arc that cuts off the corner `b`
if `b` is alone on its side there. -/
theorem isCornerArc_of_alone (h : IsDiscSeparating P D) (hba : b ≠ a)
    (hb : ∀ i, i ≠ a → i ≠ b → (i ∈ P ↔ b ∉ P)) : IsCornerArc a b (D ∩ faceSet a) := by
  obtain ⟨φ, c, hφ, hneg, hpos, rfl⟩ := h
  rw [hφ.image_inter_faceSet, inter_comm]
  refine IsCornerArc.image ?_ hφ
  have hid : IsFaceMap a id := isFacePreserving_refl.isFaceMap a
  by_cases hbP : b ∈ P
  · exact ⟨hba, id, c, hid, hneg b hbP,
      fun i hia hib => hpos i fun hiP => (hb i hia hib).1 hiP hbP, by rw [image_id]⟩
  · refine ⟨hba, id, -c, hid, by simpa using hpos b hbP,
      fun i hia hib => by simpa using hneg i ((hb i hia hib).2 hbP), ?_⟩
    simp only [image_id, affineValue_neg, neg_eq_zero]

/-- It misses a face all of whose corners are on one side. -/
theorem inter_faceSet_eq_empty (h : IsDiscSeparating P D)
    (ha : (∀ i, i ≠ a → i ∈ P) ∨ ∀ i, i ≠ a → i ∉ P) : D ∩ faceSet a = ∅ := by
  obtain ⟨φ, c, hφ, hneg, hpos, rfl⟩ := h
  rw [hφ.image_inter_faceSet, image_eq_empty]
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rcases ha with ha | ha
  · have h1 := affineValue_pos_of_mem_faceSet (c := -c)
      (fun i hi => by simpa using hneg i (ha i hi)) hx.2
    rw [affineValue_neg, show affineValue c x = 0 from hx.1, neg_zero] at h1
    exact lt_irrefl _ h1
  · exact (affineValue_pos_of_mem_faceSet (fun i hi => hpos i (ha i hi)) hx.2).ne' hx.1

/-- `Z` cuts off the corner `β a` of each face `a`, or misses the face if `β a = a`. -/
def HasCorners (β : Fin 4 → Fin 4) (Z : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∀ a, (β a ≠ a → IsCornerArc a (β a) (Z ∩ faceSet a)) ∧ (β a = a → Z ∩ faceSet a = ∅)

open Classical in
/-- The trace in a face as a layout of at most one arc. -/
theorem HasCorners.isArcLayout {β : Fin 4 → Fin 4} {Z : Set (stdSimplex ℝ (Fin 4))}
    (h : HasCorners β Z) (a : Fin 4) :
    IsArcLayout a (fun b => if β a = b ∧ b ≠ a then 1 else 0) (fun _ _ => Z ∩ faceSet a) ∧
      layoutUnion (fun b => if β a = b ∧ b ≠ a then 1 else 0) (fun _ _ => Z ∩ faceSet a) =
        Z ∩ faceSet a := by
  have hone : ∀ {b : Fin 4} {i : ℕ}, (i < if β a = b ∧ b ≠ a then 1 else 0) →
      β a = b ∧ b ≠ a ∧ i = 0 := fun {b i} hi => by
    split_ifs at hi with hb
    · exact ⟨hb.1, hb.2, by omega⟩
    · omega
  refine ⟨⟨fun b i hi => ?_, fun b i hi b' i' hi' hne => ?_, fun b c _ _ i j hij hj => ?_⟩, ?_⟩
  · obtain ⟨rfl, hb, -⟩ := hone hi
    exact (h a).1 hb
  · obtain ⟨rfl, -, rfl⟩ := hone hi
    obtain ⟨rfl, -, rfl⟩ := hone hi'
    exact absurd rfl hne
  · obtain ⟨-, -, rfl⟩ := hone hj
    omega
  · ext x
    rw [mem_layoutUnion]
    constructor
    · rintro ⟨b, i, -, hx⟩
      exact hx
    · intro hx
      have hb : β a ≠ a := fun hβ => ((h a).2 hβ).subset hx
      exact ⟨β a, 0, by simp [hb], hx⟩

/-- A set that meets the faces in corner arcs misses the vertices. -/
theorem HasCorners.cornerPoint_notMem {β : Fin 4 → Fin 4} {Z : Set (stdSimplex ℝ (Fin 4))}
    (h : HasCorners β Z) (v : Fin 4) : cornerPoint v ∉ Z := fun hv => by
  obtain ⟨a, hav⟩ := exists_ne v
  have hva : cornerPoint v ∈ Z ∩ faceSet a := ⟨hv, cornerPoint_mem_faceSet hav.symm⟩
  have hc := (h a).1 fun hβ => ((h a).2 hβ).subset hva
  by_cases hvb : v = β a
  · obtain ⟨F, -, hF0, hFb, -⟩ := hc.exists_side
    rw [← hvb] at hFb
    exact hFb.ne ((hF0 _ hva.2).2 hva)
  · exact hc.notMem_edgeOf hvb hvb hva fun i hi _ => by
      rw [cornerPoint_apply, Pi.single_eq_of_ne hi]

/-- The edges that are crossed join a corner that is cut off to another one. -/
theorem HasCorners.inter_edgeOf_nonempty_iff {β : Fin 4 → Fin 4} {Z : Set (stdSimplex ℝ (Fin 4))}
    (h : HasCorners β Z) {a c d : Fin 4} (hca : c ≠ a) (hda : d ≠ a) (hcd : c ≠ d) :
    (Z ∩ edgeOf c d).Nonempty ↔ β a = c ∨ β a = d := by
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hxa : x ∈ Z ∩ faceSet a := ⟨hx, edgeOf_subset_faceSet hca hda hxe⟩
    have hc := (h a).1 fun hβ => ((h a).2 hβ).subset hxa
    by_contra hcon
    push Not at hcon
    exact hc.notMem_edgeOf hcon.1.symm hcon.2.symm hxa hxe
  · rintro (hβ | hβ)
    · obtain ⟨u, hu, -⟩ := ((h a).1 (hβ ▸ hca)).existsUnique_end hda (hβ ▸ hcd.symm)
      exact ⟨u, hu.1.1, hβ ▸ hu.2⟩
    · obtain ⟨u, hu, -⟩ := ((h a).1 (hβ ▸ hda)).existsUnique_end hca (hβ ▸ hcd)
      exact ⟨u, hu.1.1, edgeOf_comm c d ▸ hβ ▸ hu.2⟩

/-- The corners that are cut off are all the same vertex, or each of two pairs of faces cuts off
the corners opposite to them. -/
theorem HasCorners.exists_pattern {β : Fin 4 → Fin 4} {Z : Set (stdSimplex ℝ (Fin 4))}
    (h : HasCorners β Z) {a : Fin 4} (ha : β a ≠ a) :
    (∃ v, ∀ i, β i = v) ∨ ∃ v w, v ≠ w ∧ β v = w ∧ β w = v ∧
      ∀ i, i ≠ v → i ≠ w → β i ≠ i ∧ β i ≠ v ∧ β i ≠ w := by
  have key : ∀ p q c d : Fin 4, p ≠ q → c ≠ d → c ≠ p → c ≠ q → d ≠ p → d ≠ q →
      (β p = c ∨ β p = d ↔ β q = c ∨ β q = d) := fun p q c d _ hcd hcp hcq hdp hdq =>
    (h.inter_edgeOf_nonempty_iff hcp hdp hcd).symm.trans (h.inter_edgeOf_nonempty_iff hcq hdq hcd)
  generalize hv : β a = v at ha
  obtain ⟨c, d, hca, hda, hcv, hdv, hcd, huniv⟩ := (by decide : ∀ a v : Fin 4, v ≠ a →
    ∃ c d, c ≠ a ∧ d ≠ a ∧ c ≠ v ∧ d ≠ v ∧ c ≠ d ∧ ∀ i, i = a ∨ i = v ∨ i = c ∨ i = d) a v ha
  have h1 := key a d v c hda.symm hcv.symm ha hdv.symm hca hcd
  have h2 := key a c v d hca.symm hdv.symm ha hcv.symm hda hcd.symm
  have h3 := key a v c d ha.symm hcd hca hcv hda hdv
  have h4 := key c d v a hcd ha hcv.symm hdv.symm hca.symm hda.symm
  have h5 := key v d a c hdv.symm hca.symm ha.symm hda.symm hcv hcd
  rw [hv] at h1 h2 h3
  have hβv : β v = v ∨ β v = a := by
    rcases huniv (β v) with h | h | h | h
    · exact Or.inr h
    · exact Or.inl h
    · exact ((h3.2 (Or.inl h)).elim hcv.symm hdv.symm).elim
    · exact ((h3.2 (Or.inr h)).elim hcv.symm hdv.symm).elim
  have hβd : β d = v ∨ β d = c := h1.1 (Or.inl rfl)
  have hβc : β c = v ∨ β c = d := h2.1 (Or.inl rfl)
  rcases hβv with e | e
  · rw [e] at h5
    have hd : β d = v := hβd.resolve_right fun hdc => (h5.2 (Or.inr hdc)).elim ha hcv.symm
    have hc : β c = v := (h4.2 (Or.inl hd)).resolve_right fun hca' => by
      rw [hca'] at hβc
      rcases hβc with h | h
      exacts [ha h.symm, hda h.symm]
    refine Or.inl ⟨v, fun i => ?_⟩
    rcases huniv i with rfl | rfl | rfl | rfl <;> assumption
  · rw [e] at h5
    have hd : β d = c := (h5.1 (Or.inl rfl)).resolve_left fun hda' => by
      rw [hda'] at hβd
      rcases hβd with h | h
      exacts [ha h.symm, hca h.symm]
    have hc : β c = d := hβc.resolve_left fun hcv' => by
      have := h4.1 (Or.inl hcv')
      rw [hd] at this
      exact this.elim hcv hca
    refine Or.inr ⟨v, a, ha, e, hv, fun i hiv hia => ?_⟩
    rcases huniv i with rfl | rfl | rfl | rfl
    · exact absurd rfl hia
    · exact absurd rfl hiv
    · rw [hc]
      exact ⟨hcd.symm, hdv, hda⟩
    · rw [hd]
      exact ⟨hcd, hcv, hca⟩

/-- The trace on the boundary is the union of those on the faces. -/
theorem inter_simplexBoundary (Z : Set (stdSimplex ℝ (Fin 4))) :
    Z ∩ simplexBoundary = ⋃ a, Z ∩ faceSet a := by
  rw [← inter_iUnion]
  congr 1
  ext x
  simp [simplexBoundary, faceSet]

/-- **Discs with the same trace.** A disc that cuts the tetrahedron into two balls and cuts off the
same corners of the faces as a disc between `P` and the other vertices is such a disc. -/
theorem isDiscSeparating_of_hasCorners {β : Fin 4 → Fin 4} {D₀ : Set (stdSimplex ℝ (Fin 4))}
    (hD : ∃ A B, BallCut.IsCut (EuclideanSpace ℝ (Fin 3)) ℂ simplexBoundary D A B)
    (hβ : HasCorners β D) (h₀ : IsDiscSeparating P D₀) (hP : P.Nonempty) (hP' : P ≠ Finset.univ)
    (hβ₀ : HasCorners β D₀) : IsDiscSeparating P D := by
  choose Φ hΦ hΦ0 hΦ1 using fun a => exists_faceIsotopy (hβ₀.isArcLayout a).1 (hβ.isArcLayout a).1
    (hβ₀.isArcLayout a).2 (hβ.isArcLayout a).2 hβ₀.cornerPoint_notMem hβ.cornerPoint_notMem
  obtain ⟨b, hb, hbb, hb0⟩ := exists_boundaryFamily hΦ
  obtain ⟨_, _, hcut, -, -⟩ := (h₀.isNormalDisc hP hP').isGoodCut
  have hbD : (fun x => b (1, x)) '' (D₀ ∩ simplexBoundary) = D ∩ simplexBoundary := by
    rw [inter_simplexBoundary, inter_simplexBoundary, image_iUnion]
    refine iUnion_congr fun a => ?_
    rw [← hΦ1 a]
    exact image_congr fun x hx => hb a 1 x hx.2
  obtain ⟨φ, hφ, hφD⟩ := BallCut.exists_homeomorph_image_eq (n := 1) isBallPair_tetrahedron
    (D := fun _ => D₀) (D' := fun _ => D) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => ⟨_, _, hcut⟩) (fun _ => hD)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (g := fun x => b (1, x))
    (by fun_prop) (hbb 1) (fun _ => hbD)
  have hface : IsFacePreserving φ := fun x i => by
    by_cases hx : x ∈ simplexBoundary
    · rw [hφ hx]
      exact hb0 1 x hx i
    · refine ⟨fun hi => absurd ?_ hx, fun hi => absurd ⟨i, hi⟩ hx⟩
      obtain ⟨y, hy, hyx⟩ := (hbb 1).surjOn (show φ x ∈ simplexBoundary from ⟨i, hi⟩)
      exact φ.injective ((hφ hy).trans hyx) ▸ hy
  obtain ⟨φ₀, c, hφ₀, hneg, hpos, rfl⟩ := h₀
  exact ⟨φ₀.trans φ, c, fun x i => (hface _ i).trans (hφ₀ x i), hneg, hpos, by
    rw [← hφD 0, ← image_comp]; rfl⟩

/-- `D` is a disc properly embedded in the tetrahedron that cuts it into two balls. -/
def IsProperDisc (D : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ A B, BallCut.IsCut (EuclideanSpace ℝ (Fin 3)) ℂ simplexBoundary D A B

/-- The boundary of `D` is `n` normal arcs, which lie in different faces. -/
def HasNormalArcs (n : ℕ) (D : Set (stdSimplex ℝ (Fin 4))) : Prop :=
  ∃ (F : Finset (Fin 4)) (𝒜 : Fin 4 → Set (stdSimplex ℝ (Fin 4))), F.card = n ∧
    (∀ a ∈ F, IsNormalArc a (𝒜 a)) ∧ D ∩ simplexBoundary = ⋃ a ∈ F, 𝒜 a

/-- A disc with corner arcs in the faces of `F` and in no others has a boundary of normal arcs. -/
theorem hasNormalArcs_of_corners (h : ∀ a ∈ F, ∃ b, IsCornerArc a b (D ∩ faceSet a))
    (h' : ∀ a ∉ F, D ∩ faceSet a = ∅) : HasNormalArcs F.card D := by
  refine ⟨F, fun a => D ∩ faceSet a, rfl, fun a ha => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := h a ha
    exact isNormalArc_of_isCornerArc hb
  · rw [inter_simplexBoundary]
    refine Subset.antisymm (iUnion_subset fun a => ?_) (iUnion₂_subset fun a _ =>
      subset_iUnion (fun a => D ∩ faceSet a) a)
    by_cases ha : a ∈ F
    · exact subset_biUnion_of_mem (u := fun a => D ∩ faceSet a) ha
    · rw [h' a ha]
      exact empty_subset _

/-- A disc that cuts off the vertex `v` is a triangle. -/
theorem hasNormalArcs_three {v : Fin 4} (h : IsDiscSeparating {v} D) : HasNormalArcs 3 D := by
  have hF := hasNormalArcs_of_corners (D := D) (F := Finset.univ.erase v) (fun a ha =>
    ⟨v, isCornerArc_of_alone h (Finset.ne_of_mem_erase ha).symm fun i _ hiv => by simp [hiv]⟩)
    fun a ha => inter_faceSet_eq_empty h (Or.inr fun i hi => by
      obtain rfl : a = v := by simpa using ha
      simpa using hi)
  rwa [Finset.card_erase_of_mem (Finset.mem_univ v)] at hF

/-- A disc that separates `v` and `w` from the other vertices is a square. -/
theorem hasNormalArcs_four {v w : Fin 4} (hvw : v ≠ w) (h : IsDiscSeparating {v, w} D) :
    HasNormalArcs 4 D := by
  refine hasNormalArcs_of_corners (D := D) (F := Finset.univ) (fun a _ => ?_)
    fun a ha => absurd (Finset.mem_univ a) ha
  obtain ⟨b, hba, hb⟩ := (by decide : ∀ v w a : Fin 4, v ≠ w → ∃ b, b ≠ a ∧
    ∀ i, i ≠ a → i ≠ b → (i ∈ ({v, w} : Finset (Fin 4)) ↔ b ∉ ({v, w} : Finset (Fin 4)))) v w a hvw
  exact ⟨b, isCornerArc_of_alone h hba hb⟩

/-- A normal disc cuts the tetrahedron into two balls. -/
theorem isProperDisc (h : IsNormalDisc D) : IsProperDisc D := by
  obtain ⟨A, B, h, -⟩ := h.isGoodCut
  exact ⟨A, B, h⟩

/-- The flat disc between `P` and the other vertices. -/
theorem isDiscSeparating_flat (P : Finset (Fin 4)) :
    IsDiscSeparating P {x | affineValue (fun i => if i ∈ P then -1 else 1) x = 0} :=
  ⟨Homeomorph.refl _, fun i => if i ∈ P then -1 else 1, isFacePreserving_refl,
    fun i hi => by simp [hi], fun i hi => by simp [hi], by simp⟩

/-- A properly embedded disc whose boundary is normal arcs in the faces of `F` cuts off one vertex,
and `F` has three members, or separates two vertices from two, and `F` has four. -/
theorem exists_isDiscSeparating (hD : IsProperDisc D) (hA : ∀ a ∈ F, IsNormalArc a (𝒜 a))
    (hu : D ∩ simplexBoundary = ⋃ a ∈ F, 𝒜 a) :
    (F.card = 3 ∧ ∃ v, IsDiscSeparating {v} D) ∨
      F.card = 4 ∧ ∃ v w, v ≠ w ∧ IsDiscSeparating {v, w} D := by
  classical
  obtain ⟨_, _, hcut⟩ := id hD
  have hin : ∀ a ∈ F, D ∩ faceSet a = 𝒜 a := fun a ha => by
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hu.subset ⟨hx.1, a, hx.2⟩)
      by_cases hac : a = c
      · exact hac ▸ hxc
      · exact (mem_of_end hcut.disc hA hu hc hxc hac hx.2).2
    · exact ⟨(hu.symm.subset (mem_iUnion₂.2 ⟨a, ha, hx⟩)).1, (hA a ha).subset_faceSet hx⟩
  have hout : ∀ a ∉ F, D ∩ faceSet a = ∅ := fun a ha => by
    refine eq_empty_of_forall_notMem fun x hx => ha ?_
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hu.subset ⟨hx.1, a, hx.2⟩)
    by_cases hac : a = c
    · exact hac ▸ hc
    · exact (mem_of_end hcut.disc hA hu hc hxc hac hx.2).1
  choose β₀ hβ₀ using fun a (ha : a ∈ F) => (hA a ha).exists_isCornerArc
  let β : Fin 4 → Fin 4 := fun a => if ha : a ∈ F then β₀ a ha else a
  have hβF : ∀ a, β a ≠ a ↔ a ∈ F := fun a => by
    by_cases ha : a ∈ F
    · simpa [β, ha] using (hβ₀ a ha).1
    · simp [β, ha]
  have hβ : HasCorners β D := fun a => ⟨fun h => by
    have ha := (hβF a).1 h
    rw [hin a ha, show β a = β₀ a ha from dif_pos ha]
    exact hβ₀ a ha, fun h => hout a fun ha => (hβF a).2 ha h⟩
  obtain ⟨x, hx⟩ := hcut.disc.inter_nonempty
  rw [hu] at hx
  obtain ⟨a, ha, -⟩ := mem_iUnion₂.1 hx
  rcases hβ.exists_pattern ((hβF a).2 ha) with ⟨v, hv⟩ | ⟨v, w, hvw, hv, hw, hother⟩
  · have hF : F = Finset.univ.erase v := Finset.ext fun i => by
      rw [← hβF, hv]
      simp [eq_comm]
    refine Or.inl ⟨by rw [hF, Finset.card_erase_of_mem (Finset.mem_univ v)]; rfl, v, ?_⟩
    have h₀ := isDiscSeparating_flat {v}
    refine isDiscSeparating_of_hasCorners hD hβ h₀ (Finset.singleton_nonempty v) (fun h => ?_)
      fun i => ⟨fun hi => ?_, fun hi => ?_⟩
    · simpa using congrArg Finset.card h
    · rw [hv] at hi ⊢
      exact isCornerArc_of_alone h₀ hi fun j _ hjv => by simp [hjv]
    · obtain rfl : v = i := (hv i).symm.trans hi
      exact inter_faceSet_eq_empty h₀ (Or.inr fun j hj => by simpa using hj)
  · have hne : ∀ i, β i ≠ i := fun i => by
      by_cases hiv : i = v
      · rw [hiv, hv]
        exact hvw.symm
      by_cases hiw : i = w
      · rw [hiw, hw]
        exact hvw
      exact (hother i hiv hiw).1
    have hF : F = Finset.univ := Finset.ext fun i => by simp [← hβF, hne]
    refine Or.inr ⟨by rw [hF]; rfl, v, w, hvw, ?_⟩
    have h₀ := isDiscSeparating_flat {v, w}
    refine isDiscSeparating_of_hasCorners hD hβ h₀ ⟨v, by simp⟩ (fun h => ?_)
      fun i => ⟨fun hi => isCornerArc_of_alone h₀ hi ?_, fun hi => absurd hi (hne i)⟩
    · have := congrArg Finset.card h
      rw [Finset.card_pair hvw] at this
      simp at this
    · by_cases hiv : i = v
      · rw [hiv, hv]
        exact fun j hjv hjw => by simp [hjv, hjw]
      by_cases hiw : i = w
      · rw [hiw, hw]
        exact fun j hjw hjv => by simp [hjv, hjw]
      obtain ⟨h1, h2, h3⟩ := hother i hiv hiw
      exact (by decide : ∀ v w i b : Fin 4, v ≠ w → i ≠ v → i ≠ w → b ≠ i → b ≠ v → b ≠ w →
        ∀ j, j ≠ i → j ≠ b → (j ∈ ({v, w} : Finset (Fin 4)) ↔ b ∉ ({v, w} : Finset (Fin 4))))
          v w i (β i) hvw hiv hiw h1 h2 h3

/-- **Triangles.** A disc cuts off one vertex exactly when it is properly embedded and its boundary
is three normal arcs. -/
theorem isTriangle_iff : (∃ v, IsDiscSeparating {v} D) ↔ IsProperDisc D ∧ HasNormalArcs 3 D := by
  refine ⟨fun ⟨v, h⟩ => ⟨isProperDisc (h.isNormalDisc (Finset.singleton_nonempty v) fun e => ?_),
    hasNormalArcs_three h⟩, fun ⟨hD, F, 𝒜, hF, hA, hu⟩ => ?_⟩
  · simpa using congrArg Finset.card e
  · rcases exists_isDiscSeparating hD hA hu with h | h
    · exact h.2
    · omega

/-- **Squares.** A disc separates two vertices from the other two exactly when it is properly
embedded and its boundary is four normal arcs. -/
theorem isSquare_iff :
    (∃ v w, v ≠ w ∧ IsDiscSeparating {v, w} D) ↔ IsProperDisc D ∧ HasNormalArcs 4 D := by
  refine ⟨fun ⟨v, w, hvw, h⟩ => ⟨isProperDisc (h.isNormalDisc ⟨v, by simp⟩ fun e => ?_),
    hasNormalArcs_four hvw h⟩, fun ⟨hD, F, 𝒜, hF, hA, hu⟩ => ?_⟩
  · have := congrArg Finset.card e
    rw [Finset.card_pair hvw] at this
    simp at this
  · rcases exists_isDiscSeparating hD hA hu with h | h
    · omega
    · exact h.2

/-- **Normal discs.** The normal discs are the properly embedded discs whose boundary is three
normal arcs or four. -/
theorem isNormalDisc_iff :
    IsNormalDisc D ↔ IsProperDisc D ∧ (HasNormalArcs 3 D ∨ HasNormalArcs 4 D) := by
  rw [and_or_left, ← isTriangle_iff, ← isSquare_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_isPieceOfType
    rw [isPieceOfType_disc] at hk
    rcases (by decide : ∀ k : Fin 7, (∃ v, separatedCorners k = {v}) ∨
      ∃ v w, v ≠ w ∧ separatedCorners k = {v, w}) k with ⟨v, hv⟩ | ⟨v, w, hvw, hv⟩
    · exact Or.inl ⟨v, hv ▸ hk⟩
    · exact Or.inr ⟨v, w, hvw, hv ▸ hk⟩
  · rintro (⟨v, h⟩ | ⟨v, w, hvw, h⟩)
    · exact h.isNormalDisc (Finset.singleton_nonempty v) fun e => by
        simpa using congrArg Finset.card e
    · exact h.isNormalDisc ⟨v, by simp⟩ fun e => by
        have := congrArg Finset.card e
        rw [Finset.card_pair hvw] at this
        simp at this

end Checks.NormalDisc
