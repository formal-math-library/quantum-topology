/-
Balls with two holes with a given picture.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.BallSeat
import Canon.Lemmas.DefectTQFT.Gray.Realise.BoundarySubdivision
import Canon.Lemmas.DefectTQFT.Gray.Realise.Layers
import Canon.Lemmas.DefectTQFT.Gray.Realise.ProductModel
import Canon.Lemmas.DefectTQFT.Bord.TensorLaws

/-!
# Balls with two holes with a given picture

A bent semilinear picture on a box less two inner cubes, with local models inside, which shows
spheres along a collar frame near the boundary and on the unit cubes around the two holes, is a
bordism from the two inner spheres to the outer one: triangulate it less two layers at each of the
three ends on subdivisions of the spheres, then glue the collars that undo the subdivisions.

## Main results

* `DefectTQFT.evalAt_tensor`, `DefectTQFT.isPictured_cylinder_tensor`.
* `DefectTQFT.exists_pictured_ballWithHoles`.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

section Tensor

variable {D : DefectData.{u} 3} {M M' : DefectObj D}

/-- The simplices of the summands are simplices of a disjoint union. -/
theorem image_mem_faces_tensor :
    (∀ s ∈ M.complex.faces, s.image (2 * ·) ∈ (M.tensor M').complex.faces) ∧
      ∀ s ∈ M'.complex.faces, s.image (2 * · + 1) ∈ (M.tensor M').complex.faces :=
  ⟨fun s hs => (Set.ext_iff.1 (faces_union _ _) _).2
      (.inl ((mem_faces_map (injOn_two_mul _)).2 ⟨s, hs, rfl⟩)),
    fun s hs => (Set.ext_iff.1 (faces_union _ _) _).2
      (.inr ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨s, hs, rfl⟩))⟩

/-- The places of a disjoint union are those of its summands. -/
theorem range_tensorPlace (ρ : M.complex.Space → Fin 3 → ℝ) (ρ' : M'.complex.Space → Fin 3 → ℝ) :
    range (tensorPlace ρ ρ') = range ρ ∪ range ρ' := by
  refine subset_antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨z, rfl⟩
    rcases exists_tensor_point M M' z with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact .inl ⟨x, (tensorPlace_left x z hx).symm⟩
    · exact .inr ⟨x, (tensorPlace_right x z hx).symm⟩
  · rintro _ ⟨x, rfl⟩
    have hz := markPoint_mem_points ((image_mem_faces_tensor (M' := M')).1 _ x.2.2.2.1)
      (injOn_two_mul _) x.2.1 (sum_eq_one M.complex x (Finset.filter_subset _ _) subset_rfl)
    exact ⟨⟨_, hz⟩, tensorPlace_left x _ (markPoint_support _ _ x)⟩
  · rintro _ ⟨x, rfl⟩
    have hz := markPoint_mem_points ((image_mem_faces_tensor (M := M)).2 _ x.2.2.2.1)
      (injOn_two_mul_add_one _) x.2.1
      (sum_eq_one M'.complex x (Finset.filter_subset _ _) subset_rfl)
    exact ⟨⟨_, hz⟩, tensorPlace_right x _ (markPoint_support _ _ x)⟩

/-- Places of the vertices of two objects place the vertices of their disjoint union. -/
theorem evalAt_tensor (g g' : ℕ → Fin 3 → ℝ) (z : (M.tensor M').complex.Space) :
    evalAt (M.tensor M').complex (fun v => if v % 2 = 0 then g (v / 2) else g' (v / 2)) z =
      tensorPlace (evalAt M.complex g) (evalAt M'.complex g') z := by
  have key : ∀ (A : DefectObj D) (m : ℕ → ℕ) (h : ℕ → Fin 3 → ℝ), Function.Injective m →
      (∀ s ∈ A.complex.faces, s.image m ∈ (M.tensor M').complex.faces) →
      (∀ v, (if m v % 2 = 0 then g (m v / 2) else g' (m v / 2)) = h v) → ∀ x : A.complex.Space,
      z.1 = markPoint m A.complex.vertexFinset x.1 →
        evalAt (M.tensor M').complex (fun v => if v % 2 = 0 then g (v / 2) else g' (v / 2)) z =
          evalAt A.complex h x := by
    intro A m h hm hf hgh x hz
    rw [evalAt, evalAt, ← Finset.sum_subset (s₁ := A.complex.vertexFinset.image m) (fun p hp => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
        exact subset_vertexFinset (hf _ (mem_vertexFinset.1 hv))
          (Finset.mem_image_of_mem _ (Finset.mem_singleton_self v)))
      (fun p _ hp => by rw [hz, markPoint_eq_zero hp, zero_smul]), Finset.sum_image hm.injOn]
    exact Finset.sum_congr rfl fun v hv => by rw [hz, markPoint_apply hm.injOn hv, hgh]
  rcases exists_tensor_point M M' z with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [tensorPlace_left x z hx]
    exact key M (2 * ·) g (fun a b e => by simpa using e) image_mem_faces_tensor.1
      (fun v => by simp) x hx
  · rw [tensorPlace_right x z hx]
    exact key M' (2 * · + 1) g' (fun a b e => by simpa using e) image_mem_faces_tensor.2
      (fun v => by simp [Nat.add_mod, Nat.mul_add_div]) x hx

/-- The cylinder on a disjoint union is pictured where the cylinders on the summands are. -/
theorem isPictured_cylinder_tensor {μ : (Fin 3 → ℝ) → Mark D.Label} {Y Y' : Set (Fin 3 → ℝ)}
    {ρ σ : M.complex.Space → Fin 3 → ℝ} {ρ' σ' : M'.complex.Space → Fin 3 → ℝ}
    (hvol : IsVolume (Y ∪ Y') (markLabel μ) (markVolume μ fun _ => []))
    (h : (Prebordism.cylinder M).IsPictured Y μ ρ σ)
    (h' : (Prebordism.cylinder M').IsPictured Y' μ ρ' σ') (hd : Disjoint Y Y') :
    (Prebordism.cylinder (M.tensor M')).IsPictured (Y ∪ Y') μ (tensorPlace ρ ρ')
      (tensorPlace σ σ') :=
  Prebordism.IsPictured.of_isoRelEnds
    ((Prebordism.hasEnds_cylinder M).tensor (Prebordism.hasEnds_cylinder M'))
    (Prebordism.IsDrawn.tensor (Prebordism.hasEnds_cylinder M) (Prebordism.hasEnds_cylinder M')
      (hvol.mono subset_union_left) (hvol.mono subset_union_right) h h' hd tensorPlace_left
      tensorPlace_right tensorPlace_left tensorPlace_right)
    (Prebordism.isoRelEnds_tensor_cylinder M M') hvol

end Tensor

/-- The image of the boundary of the cube bounds the image of the cube. -/
theorem image_cubeBoundary (A : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) :
    A '' cubeBoundary = A '' Icc 0 1 \ interior (A '' Icc 0 1) := by
  rw [cubeBoundary_eq_diff, image_sdiff A.injective, A.image_interior]

/-- The places of a sphere on the image of the boundary of the cube cover it. -/
theorem range_sphere_place {D : DefectData.{u} 3} {N : DefectObj D}
    {ν : (Fin 3 → ℝ) → Mark D.Label} {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}
    (φ : N.complex.PictureIso cubeBoundary ν n) (A : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) :
    range (fun x => A (φ.toHomeomorph x).1) = A '' Icc 0 1 \ interior (A '' Icc 0 1) := by
  rw [← image_cubeBoundary]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact mem_image_of_mem A (φ.toHomeomorph x).2
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨x, hx⟩ := φ.toHomeomorph.surjective ⟨q, hq⟩
    exact ⟨x, by simp [hx]⟩

/-- Membership in the image of the cube and in that of its interior is semilinear. -/
theorem isSemilinear_mem_image_cube {A : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hA : IsPiecewiseAffine A.symm) :
    IsSemilinear fun r => (r ∈ A '' Icc 0 1, r ∈ interior (A '' Icc 0 1)) := by
  have hle : ∀ i, IsSemilinear fun q : Fin 3 → ℝ => 0 ≤ q i ∧ q i ≤ 1 := fun i =>
    ((IsPiecewiseAffine.const (E := Fin 3 → ℝ) (0 : ℝ)).isSemilinear_le
      (IsPiecewiseAffine.id.apply i)).and
        ((IsPiecewiseAffine.id.apply i).isSemilinear_le (IsPiecewiseAffine.const 1))
  have hcube : IsSemilinear fun q : Fin 3 → ℝ => q ∈ Icc (0 : Fin 3 → ℝ) 1 := by
    convert (hle 0).and ((hle 1).and (hle 2)) using 2 with q
    simp [Pi.le_def, Fin.forall_fin_succ]
    tauto
  have h := (hcube.map₂ isSemilinear_mem_cubeBoundary fun p b => (p, p ∧ ¬b)).comp hA
  convert h using 2 with r
  rw [← A.image_interior, A.image_eq_preimage_symm, A.image_eq_preimage_symm, cubeBoundary_eq_diff]
  simp only [mem_preimage, Set.mem_sdiff, Prod.mk.injEq, true_and]
  exact propext ⟨fun hi => ⟨interior_subset hi, fun hb => hb.2 hi⟩,
    fun ⟨hc, hb⟩ => by_contra fun hi => hb ⟨hc, hi⟩⟩

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b}

/-- A bent semilinear picture on a box with two holes, with local models inside, that shows a
sphere along a collar frame and spheres on the unit cubes of the holes, is a bordism from the two
spheres around the holes to the outer one, whatever their charts. -/
theorem exists_pictured_ballWithHoles (hglyph : glyph.IsLineOrFold) {X X' : StepSequence G f g}
    {a₁ b₁ a₂ b₂ : D.Label 3}
    {f₁ g₁ : SurfaceWord A.data a₁ b₁} {f₂ g₂ : SurfaceWord A.data a₂ b₂}
    {U U' : StepSequence G f₁ g₁} {V V' : StepSequence G f₂ g₂}
    {N S T : DefectObj D}
    (ψ : N.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q])
    (ψS : S.complex.PictureIso cubeBoundary (sphereMark glyph U U') fun q => [cubeOutward q])
    (ψT : T.complex.PictureIso cubeBoundary (sphereMark glyph V V') fun q => [cubeOutward q])
    {size : Fin 3 → ℝ} {μ ν : (Fin 3 → ℝ) → Mark D.Label} {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    {δ : ℝ} (hF : IsCollarFrame (sphereMark glyph X X') size μ F δ ν) {o o' : Fin 3 → ℝ}
    (ho : ∀ i, 0 ≤ o i ∧ o i + 1 ≤ size i) (ho' : ∀ i, 0 ≤ o' i ∧ o' i + 1 ≤ size i)
    (hoo : ∃ i, o i + 1 ≤ o' i ∨ o' i + 1 ≤ o i)
    (hS : ∀ p ∈ Icc (fun _ => -1 / 2) (fun _ => 3 / 2 : Fin 3 → ℝ), (∃ i, p i ≤ 0 ∨ 1 ≤ p i) →
      μ (holePlace o p) = sphereCell glyph U U' p)
    (hT : ∀ p ∈ Icc (fun _ => -1 / 2) (fun _ => 3 / 2 : Fin 3 → ℝ), (∃ i, p i ≤ 0 ∨ 1 ≤ p i) →
      μ (holePlace o' p) = sphereCell glyph V V' p)
    (hμ : IsBentPicture μ (boxWithHoles size [o, o'])) (hsemi : IsSemilinear μ)
    (hmodel : ∀ p, boxWithHoles size [o, o'] ∈ 𝓝 p → HasLocalModel μ p) :
    ∃ W : DefectBordism (S.tensor T) N,
      W.toPrebordism.IsPictured (boxWithHoles size [o, o']) μ
        (tensorPlace (fun x => holePlace o (ψS.toHomeomorph x).1)
          fun x => holePlace o' (ψT.toHomeomorph x).1)
        fun x => F (ψ.toHomeomorph x).1 := by
  classical
  have hline : glyph.IsLineOrTurn := hglyph.isLineOrTurn
  set P := boxWithHoles size [o, o'] with hP
  have hvolP := hμ.isTame.isVolume
  set cube : Set (Fin 3 → ℝ) := Icc 0 1 with hcube
  have hclosed : ∀ B : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), IsClosed (B '' cube) := fun B =>
    (isCompact_Icc.image B.continuous).isClosed
  have hPmem : ∀ r, r ∈ P ↔ r ∈ Icc 0 size ∧ (∃ i, r i - o i ≤ 1 / 4 ∨ 3 / 4 ≤ r i - o i) ∧
      ∃ i, r i - o' i ≤ 1 / 4 ∨ 3 / 4 ≤ r i - o' i := fun r => by
    simp [hP, boxWithHoles, Pi.le_def, forall_and]
  have hsep : ∀ r : Fin 3 → ℝ, (∀ i, r i - o i ∈ Ioo (0 : ℝ) 1) →
      (∀ i, r i - o' i ∈ Ioo (0 : ℝ) 1) → False := fun r h h' => by
    obtain ⟨i, hi⟩ := hoo
    rcases hi with hi | hi <;> linarith [(h i).1, (h i).2, (h' i).1, (h' i).2]
  -- the layers around the holes
  obtain ⟨R, hR0, hRL, hR3⟩ := exists_holeLayers hline U U' hS hμ fun r hr hr' => by
    refine (hPmem r).2 ⟨⟨fun i => ?_, fun i => ?_⟩, hr', ?_⟩
    · show 0 ≤ r i
      linarith [(hr i).1, (ho i).1]
    · linarith [(hr i).2, (ho i).2]
    · by_contra hn
      simp only [not_exists, not_or, not_le] at hn
      exact hsep r hr fun i => ⟨by linarith [(hn i).1], by linarith [(hn i).2]⟩
  obtain ⟨R', hR0', hRL', hR3'⟩ := exists_holeLayers hline V V' hT hμ fun r hr hr' => by
    refine (hPmem r).2 ⟨⟨fun i => ?_, fun i => ?_⟩, ?_, hr'⟩
    · show 0 ≤ r i
      linarith [(hr i).1, (ho' i).1]
    · linarith [(hr i).2, (ho' i).2]
    · by_contra hn
      simp only [not_exists, not_or, not_le] at hn
      exact hsep r (fun i => ⟨by linarith [(hn i).1], by linarith [(hn i).2]⟩) hr
  have hr01 := (hRL 0 (by norm_num)).nested
  have hr12 := (hRL 1 (by norm_num)).nested
  have hr23 := (hRL 2 (by norm_num)).nested
  have hr01' := (hRL' 0 (by norm_num)).nested
  have hr12' := (hRL' 1 (by norm_num)).nested
  have hr23' := (hRL' 2 (by norm_num)).nested
  have hhole : ∀ {o : Fin 3 → ℝ} {B : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)},
      (∀ q, B q = holePlace o q) → ∀ r,
        r ∈ interior (B '' cube) ↔ ∀ i, r i - o i ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
    intro o B hB r
    rw [hcube, ← B.image_interior]
    constructor
    · rintro ⟨q, hq, rfl⟩ i
      have := mem_interior_box.1 hq i
      simp only [hB, holePlace, Pi.zero_apply, Pi.one_apply, mem_Ioo] at this ⊢
      constructor <;> linarith [this.1, this.2]
    · refine fun h => ⟨fun i => 2 * (r i - o i - 1 / 4), mem_interior_box.2 fun i => ?_,
        funext fun i => by simp [hB, holePlace]⟩
      simp only [Pi.zero_apply, Pi.one_apply, mem_Ioo]
      constructor <;> linarith [(h i).1, (h i).2]
  -- the layers inside the box
  set K := R 3 '' cube ∪ R' 3 '' cube with hKdef
  have hr3 : R 0 '' cube ⊆ R 3 '' cube :=
    hr01.trans <| interior_subset.trans <| hr12.trans <| interior_subset.trans <|
      hr23.trans interior_subset
  have hr3' : R' 0 '' cube ⊆ R' 3 '' cube :=
    hr01'.trans <| interior_subset.trans <| hr12'.trans <| interior_subset.trans <|
      hr23'.trans interior_subset
  have hKP : Icc 0 size \ K ⊆ P := fun r hr => by
    refine (hPmem r).2 ⟨hr.1, ?_, ?_⟩ <;> by_contra hn <;>
      simp only [not_exists, not_or, not_le] at hn
    · exact hr.2 (.inl (hr3 (interior_subset ((hhole hR0 r).2 hn))))
    · exact hr.2 (.inr (hr3' (interior_subset ((hhole hR0' r).2 hn))))
  have hKbox : K ⊆ interior (Icc 0 size) := by
    rintro r (hr | hr)
    · have := hR3 hr
      exact mem_interior_box.2 fun i => ⟨by simp; linarith [(this i).1, (ho i).1],
        by linarith [(this i).2, (ho i).2]⟩
    · have := hR3' hr
      exact mem_interior_box.2 fun i => ⟨by simp; linarith [(this i).1, (ho' i).1],
        by linarith [(this i).2, (ho' i).2]⟩
  obtain ⟨Q, hQ0, hQL, hKQ⟩ := exists_outerLayers (isTame_sphereMark glyph hline X X')
    (isRegularPicture_sphereMark glyph hline X X').steady hF hvolP
    ((isCompact_Icc.image (R 3).continuous).union (isCompact_Icc.image (R' 3).continuous))
    hKbox hKP
  have hq10 := (hQL 0).nested
  have hq21 := (hQL 1).nested
  have hq32 := (hQL 2).nested
  have hrK : R 3 '' cube ⊆ K := subset_union_left
  have hrK' : R' 3 '' cube ⊆ K := subset_union_right
  have hdisj : Disjoint (R 3 '' cube) (R' 3 '' cube) :=
    disjoint_left.2 fun r h h' => hsep r (hR3 h) (hR3' h')
  have hbox : Q 0 '' cube = Icc 0 size := by rw [hQ0, hcube, hF.image_cube]
  have hPeq : P = Q 0 '' cube \ (interior (R 0 '' cube) ∪ interior (R' 0 '' cube)) := by
    ext r
    rw [hPmem, hbox, Set.mem_sdiff, mem_union, hhole hR0, hhole hR0']
    simp only [mem_Ioo, not_or, not_forall, not_and_or, not_lt]
  -- the region in the middle and its triangulation
  set E := Q 2 '' cube \ (interior (R 2 '' cube) ∪ interior (R' 2 '' cube)) with hE
  have hqQ : Q 2 '' cube ⊆ Q 0 '' cube :=
    (hq21.trans interior_subset).trans (hq10.trans interior_subset)
  have hr02 : interior (R 0 '' cube) ⊆ interior (R 2 '' cube) :=
    interior_mono ((hr01.trans interior_subset).trans (hr12.trans interior_subset))
  have hr02' : interior (R' 0 '' cube) ⊆ interior (R' 2 '' cube) :=
    interior_mono ((hr01'.trans interior_subset).trans (hr12'.trans interior_subset))
  have hEP : E ⊆ P := hPeq ▸ sdiff_subset_sdiff hqQ (union_subset_union hr02 hr02')
  obtain ⟨α, cN, hcN, hsubN⟩ := exists_subdividedSphere hglyph X X' ψ (B := Q 2)
    (hQL 1).isPiecewiseAffine_inner
  obtain ⟨β, cS, hcS, hsubS⟩ := exists_subdividedSphere hglyph U U' ψS (B := R 2)
    (hRL 2 (by norm_num)).isPiecewiseAffine_inner
  obtain ⟨γ, cT, hcT, hsubT⟩ := exists_subdividedSphere hglyph V V' ψT (B := R' 2)
    (hRL' 2 (by norm_num)).isPiecewiseAffine_inner
  have hmem : IsSemilinear fun r => r ∈ E := by
    convert ((isSemilinear_mem_image_cube (hQL 1).isPiecewiseAffine_inner).map₂
      ((isSemilinear_mem_image_cube (hRL 2 (by norm_num)).isPiecewiseAffine_inner).map₂
        (isSemilinear_mem_image_cube (hRL' 2 (by norm_num)).isPiecewiseAffine_inner) Prod.mk)
      fun q r => q.1 ∧ ¬(r.1.2 ∨ r.2.2)) using 2
    exact Iff.rfl
  have hEc : IsCompact E := (isCompact_Icc.image (Q 2).continuous).diff
    (isOpen_interior.union isOpen_interior)
  obtain ⟨m, hm⟩ := hEc.isBounded.subset_closedBall 0
  obtain ⟨T₀, hT₀, hT₀s⟩ := Geometry.SimplicialComplex.exists_simplex_superset_box 3 m
  obtain ⟨Ts, hTs, hTE, hconst⟩ := exists_subcomplex_of_isSemilinear
    (hsemi.map₂ (hcN.map₂ (hcS.map₂ hcT Prod.mk) Prod.mk) Prod.mk) hmem hEc.isClosed T₀ hT₀
    fun q hq => hT₀s <| by
      have h := mem_closedBall_zero_iff.1 (hm hq)
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
        linarith [abs_le.1 ((Real.norm_eq_abs (q i)).symm.trans_le ((norm_le_pi_norm q i).trans h)),
          le_abs_self m, neg_abs_le m]
  -- the spheres lie in the middle
  have hendQ : Q 2 '' cube \ interior (Q 2 '' cube) ⊆ E := fun r hr => by
    refine ⟨hr.1, fun h => hr.2 ?_⟩
    rcases h with h | h
    · exact hKQ 2 (hrK (hr23.trans interior_subset (interior_subset h)))
    · exact hKQ 2 (hrK' (hr23'.trans interior_subset (interior_subset h)))
  have hr2K : R 2 '' cube ⊆ K := (hr23.trans interior_subset).trans hrK
  have hr2K' : R' 2 '' cube ⊆ K := (hr23'.trans interior_subset).trans hrK'
  have hendR : R 2 '' cube \ interior (R 2 '' cube) ⊆ E := fun r hr => by
    refine ⟨interior_subset (hKQ 2 (hr2K hr.1)), fun h => ?_⟩
    rcases h with h | h
    · exact hr.2 h
    · exact disjoint_left.1 hdisj (hr23.trans interior_subset hr.1)
        (hr23'.trans interior_subset (interior_subset h))
  have hendR' : R' 2 '' cube \ interior (R' 2 '' cube) ⊆ E := fun r hr => by
    refine ⟨interior_subset (hKQ 2 (hr2K' hr.1)), fun h => ?_⟩
    rcases h with h | h
    · exact disjoint_left.1 hdisj (hr23.trans interior_subset (interior_subset h))
        (hr23'.trans interior_subset hr.1)
    · exact hr.2 h
  obtain ⟨N', φ, gN, gE, e, hgN, hfN, hontoN, he, heψ, hevN⟩ := hsubN Ts hTs
    (by rw [image_cubeBoundary, hTE]; exact hendQ)
    fun σ hσ w w' hw hw' h1 h1' => congrArg (fun z => z.2.1) (hconst σ hσ w w' hw hw' h1 h1')
  obtain ⟨S', φS, gS, gES, eS, hgS, hfS, hontoS, heS, heψS, hevS⟩ := hsubS Ts hTs
    (by rw [image_cubeBoundary, hTE]; exact hendR)
    fun σ hσ w w' hw hw' h1 h1' => congrArg (fun z => z.2.2.1) (hconst σ hσ w w' hw hw' h1 h1')
  obtain ⟨T', φT, gT, gET, eT, hgT, hfT, hontoT, heT, heψT, hevT⟩ := hsubT Ts hTs
    (by rw [image_cubeBoundary, hTE]; exact hendR')
    fun σ hσ w w' hw hw' h1 h1' => congrArg (fun z => z.2.2.2) (hconst σ hσ w w' hw hw' h1 h1')
  set gM : ℕ → Fin 3 → ℝ := fun v => if v % 2 = 0 then gS (v / 2) else gT (v / 2) with hgMdef
  have hevM : ∀ z, evalAt (S'.tensor T').complex gM z =
      tensorPlace (fun x => R 2 (φS.toHomeomorph x).1) (fun x => R' 2 (φT.toHomeomorph x).1) z :=
    fun z => by rw [hgMdef, evalAt_tensor, funext hevS, funext hevT]
  -- the vertices of the ends
  have hvert : ∀ {M : DefectObj D} {ν' : (Fin 3 → ℝ) → Mark D.Label}
      (φ' : M.complex.PictureIso cubeBoundary ν' fun q => [cubeOutward q]) {gP : ℕ → Fin 3 → ℝ}
      {B : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)},
      (∀ x, evalAt M.complex gP x = B (φ'.toHomeomorph x).1) →
      ∀ v ∈ M.complex.vertices, gP v ∈ B '' cube \ interior (B '' cube) := by
    intro M ν' φ' gP B hev v hv
    rw [hcube, ← range_sphere_place φ' B]
    let x : M.complex.Space := ⟨(Pi.single v 1 : ℕ → ℝ), mem_points_of_mem_faces (s := {v}) hv
      (fun j => by by_cases h : j = v <;> simp [h])
      (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)⟩
    exact ⟨x, ((hev x).symm.trans (evalAt_single_point gP x rfl))⟩
  have hvS := hvert φS hevS
  have hvT := hvert φT hevT
  have hvN := hvert φ hevN
  have hvM : ∀ u ∈ (S'.tensor T').complex.vertices, gM u ∈ K := fun u hu => by
    rcases mem_vertices_tensor S' T' u hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · simpa [hgMdef] using hr2K (hvS v hv).1
    · simpa [hgMdef, Nat.add_mod, Nat.mul_add_div] using hr2K' (hvT v hv).1
  have hgM : InjOn gM (S'.tensor T').complex.vertices := by
    intro u hu w hw huw
    rcases mem_vertices_tensor S' T' u hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;>
      rcases mem_vertices_tensor S' T' w hw with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      simp [hgMdef, Nat.add_mod, Nat.mul_add_div] at huw
    · rw [hgS hv hx huw]
    · exact absurd (hr23.trans interior_subset (hvS v hv).1)
        (huw ▸ disjoint_right.1 hdisj (hr23'.trans interior_subset (hvT x hx).1))
    · exact absurd (hr23.trans interior_subset (hvS x hx).1)
        (huw ▸ disjoint_right.1 hdisj (hr23'.trans interior_subset (hvT v hv).1))
    · rw [hgT hv hx huw]
  have hMface : ∀ s ∈ (S'.tensor T').complex.faces, s.image gM ∈ Ts.faces := fun s hs => by
    rcases (faces_union (S'.complex.map (2 * ·)) (T'.complex.map (2 * · + 1))).subset hs with h | h
    · obtain ⟨t, ht, rfl⟩ := (mem_faces_map (injOn_two_mul _)).1 h
      rw [Finset.image_image]
      simpa [hgMdef, Function.comp_def] using hfS t ht
    · obtain ⟨t, ht, rfl⟩ := (mem_faces_map (injOn_two_mul_add_one _)).1 h
      rw [Finset.image_image]
      simpa [hgMdef, Function.comp_def, Nat.add_mod, Nat.mul_add_div] using hfT t ht
  -- the middle bordism
  set L := fun B C : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) => C '' cube \ interior (B '' cube) with hL
  have hL2 : L (R 2) (R 3) ⊆ P ∧ L (R' 2) (R' 3) ⊆ P := by
    constructor <;> rw [hPeq] <;> refine fun r hr => ⟨interior_subset (hKQ 0 ?_), fun h => ?_⟩
    · exact hrK hr.1
    · exact h.elim (fun h => hr.2 (hr02 h)) fun h =>
        disjoint_left.1 hdisj hr.1 (hr3' (interior_subset h))
    · exact hrK' hr.1
    · exact h.elim (fun h => disjoint_left.1 hdisj (hr3 (interior_subset h)) hr.1)
        fun h => hr.2 (hr02' h)
  have hnearM : ∀ p ∈ R 2 '' cube \ interior (R 2 '' cube) ∪
      R' 2 '' cube \ interior (R' 2 '' cube),
      ∀ᶠ r in 𝓝 p, r ∈ E ↔ r ∈ L (R 2) (R 3) ∪ L (R' 2) (R' 3) := by
    rintro p (hp | hp)
    · filter_upwards [isOpen_interior.mem_nhds (hKQ 2 (hr2K hp.1)),
        isOpen_interior.mem_nhds (hr23 hp.1), (hclosed (R' 3)).isOpen_compl.mem_nhds
          (disjoint_left.1 hdisj (hr23.trans interior_subset hp.1))] with r h₁ h₂ h₃
      refine ⟨fun h => .inl ⟨interior_subset h₂, fun h' => h.2 (.inl h')⟩, ?_⟩
      rintro (h | h)
      · exact ⟨interior_subset h₁, fun h' => h'.elim h.2 fun h' =>
          h₃ (hr23'.trans interior_subset (interior_subset h'))⟩
      · exact absurd h.1 h₃
    · filter_upwards [isOpen_interior.mem_nhds (hKQ 2 (hr2K' hp.1)),
        isOpen_interior.mem_nhds (hr23' hp.1), (hclosed (R 3)).isOpen_compl.mem_nhds
          (disjoint_right.1 hdisj (hr23'.trans interior_subset hp.1))] with r h₁ h₂ h₃
      refine ⟨fun h => .inr ⟨interior_subset h₂, fun h' => h.2 (.inr h')⟩, ?_⟩
      rintro (h | h)
      · exact absurd h.1 h₃
      · exact ⟨interior_subset h₁, fun h' => h'.elim (fun h' =>
          h₃ (hr23.trans interior_subset (interior_subset h'))) h.2⟩
  have hnearN : ∀ p ∈ Q 2 '' cube \ interior (Q 2 '' cube),
      ∀ᶠ r in 𝓝 p, r ∈ E ↔ r ∈ L (Q 3) (Q 2) := by
    intro p hp
    filter_upwards [(hclosed (Q 3)).isOpen_compl.mem_nhds fun h => hp.2 (hq32 h),
      ((isCompact_Icc.image (R 3).continuous).union
        (isCompact_Icc.image (R' 3).continuous)).isClosed.isOpen_compl.mem_nhds
          fun h => hp.2 (hKQ 2 h)] with r h₁ h₂
    exact ⟨fun h => ⟨h.1, fun h' => h₁ (interior_subset h')⟩, fun h => ⟨h.1, fun h' => h'.elim
      (fun h' => h₂ (.inl (hr23.trans interior_subset (interior_subset h'))))
      fun h' => h₂ (.inr (hr23'.trans interior_subset (interior_subset h')))⟩⟩
  obtain ⟨W, hW⟩ := exists_bordism_of_picture hμ hEP Ts hTs hTE
    (fun σ hσ w w' hw hw' h1 h1' =>
      congrArg (fun z => z.1.stratum) (hconst σ hσ w w' hw hw' h1 h1'))
    hgM hgN hMface hfN
    (disjoint_left.2 fun p ⟨u, hu, hup⟩ ⟨v, hv, hvp⟩ =>
      (hvN v hv).2 (hKQ 2 (by rw [hvp, ← hup]; exact hvM u hu)))
    ⟨L (R 2) (R 3) ∪ L (R' 2) (R' 3),
      tensorPlace (fun x => R 3 (φS.toHomeomorph x).1) (fun x => R' 3 (φT.toHomeomorph x).1),
      (isPictured_cylinder_tensor (hvolP.mono (union_subset hL2.1 hL2.2))
        ((hRL 2 (by norm_num)).isPictured φS) ((hRL' 2 (by norm_num)).isPictured φT)
        (hdisj.mono sdiff_subset sdiff_subset)).congr_places
        (fun z => (hevM z).symm) fun _ => rfl,
      fun z => hnearM _ (by
        rw [hevM]
        have h := mem_range_self (f := tensorPlace (fun x => R 2 (φS.toHomeomorph x).1)
          fun x => R' 2 (φT.toHomeomorph x).1) z
        rwa [range_tensorPlace, range_sphere_place, range_sphere_place] at h)⟩
    ⟨L (Q 3) (Q 2), fun x => Q 3 (φ.toHomeomorph x).1,
      ((hQL 2).isPictured φ).congr_places (fun _ => rfl) fun x => (hevN x).symm,
      fun x => hnearN _ (hevN x ▸ (range_sphere_place φ (Q 2)).subset ⟨x, rfl⟩)⟩
    fun p hp hpM hpN => by
      have hpE : p ∈ E := hTE ▸ Ts.convexHull_subset_space hp (subset_convexHull ℝ _ (by simp))
      have hpQ : p ∈ interior (Q 2 '' cube) := by_contra fun h =>
        hpN (hontoN p hp (by rw [image_cubeBoundary]; exact ⟨hpE.1, h⟩))
      have hpR : p ∉ R 2 '' cube := fun h => by
        obtain ⟨v, hv, e⟩ := hontoS p hp (by
          rw [image_cubeBoundary]; exact ⟨h, fun h' => hpE.2 (.inl h')⟩)
        exact hpM ⟨2 * v, mem_vertices_of_mem (image_mem_faces_tensor.1 _ hv)
          (Finset.mem_image_of_mem _ (Finset.mem_singleton_self v)), by simp [hgMdef, e]⟩
      have hpR' : p ∉ R' 2 '' cube := fun h => by
        obtain ⟨v, hv, e⟩ := hontoT p hp (by
          rw [image_cubeBoundary]; exact ⟨h, fun h' => hpE.2 (.inr h')⟩)
        exact hpM ⟨2 * v + 1, mem_vertices_of_mem (image_mem_faces_tensor.2 _ hv)
          (Finset.mem_image_of_mem _ (Finset.mem_singleton_self v)),
          by simp [hgMdef, e, Nat.add_mod, Nat.mul_add_div]⟩
      have hE' : E ∈ 𝓝 p := mem_of_superset
        ((isOpen_interior.inter ((hclosed (R 2)).union (hclosed (R' 2))).isOpen_compl).mem_nhds
          ⟨hpQ, fun h => h.elim hpR hpR'⟩)
        fun r hr => ⟨interior_subset hr.1, fun h => hr.2 (h.imp (fun h => interior_subset h)
          fun h => interior_subset h)⟩
      obtain ⟨Qc, Y, μ', C', w, qw, h1, h2, hY, h3, h4⟩ := hmodel p (mem_of_superset hE' hEP)
      exact ⟨Qc, Y, μ', C', w, qw, h1, h2, by
        filter_upwards [hE', hY] with r hr hr' using iff_of_true hr hr', h3, h4⟩
  -- the collars
  obtain ⟨WS, hWS⟩ := (hRL 0 (by norm_num)).exists_collar_out eS heS ψS φS heψS
  obtain ⟨WT, hWT⟩ := (hRL' 0 (by norm_num)).exists_collar_out eT heT ψT φT heψT
  obtain ⟨WN, hWN⟩ := (hQL 0).exists_collar e he ψ φ heψ
  have hsub : L (R 0) (R 1) ⊆ R 1 '' cube ∧ L (R' 0) (R' 1) ⊆ R' 1 '' cube :=
    ⟨sdiff_subset, sdiff_subset⟩
  have hr13 : R 1 '' cube ⊆ R 3 '' cube :=
    (hr12.trans interior_subset).trans (hr23.trans interior_subset)
  have hr13' : R' 1 '' cube ⊆ R' 3 '' cube :=
    (hr12'.trans interior_subset).trans (hr23'.trans interior_subset)
  have hd0 : Disjoint (L (R 0) (R 1)) (L (R' 0) (R' 1)) :=
    hdisj.mono (sdiff_subset.trans hr13) (sdiff_subset.trans hr13')
  have hd1 : Disjoint (L (R 1) (R 2)) (L (R' 1) (R' 2)) :=
    hdisj.mono (sdiff_subset.trans (hr23.trans interior_subset))
      (sdiff_subset.trans (hr23'.trans interior_subset))
  have hLP : L (R 0) (R 1) ∪ L (R' 0) (R' 1) ∪ (L (R 1) (R 2) ∪ L (R' 1) (R' 2)) ∪ E =
      Q 2 '' cube \ (interior (R 0 '' cube) ∪ interior (R' 0 '' cube)) := by
    have k : ∀ {x}, x ∈ R 2 '' cube → x ∈ Q 2 '' cube := fun h => interior_subset (hKQ 2 (hr2K h))
    have k' : ∀ {x}, x ∈ R' 2 '' cube → x ∈ Q 2 '' cube :=
      fun h => interior_subset (hKQ 2 (hr2K' h))
    have s : ∀ {x}, x ∈ R 2 '' cube → x ∉ R' 2 '' cube := fun h h' =>
      disjoint_left.1 hdisj (hr23.trans interior_subset h) (hr23'.trans interior_subset h')
    ext x
    constructor
    · rintro (((h | h) | h | h) | h)
      · exact ⟨k (hr12.trans interior_subset h.1), fun h' => h'.elim h.2 fun h' =>
          s (hr12.trans interior_subset h.1) (interior_subset (hr02' h'))⟩
      · exact ⟨k' (hr12'.trans interior_subset h.1), fun h' => h'.elim (fun h' =>
          s (interior_subset (hr02 h')) (hr12'.trans interior_subset h.1)) h.2⟩
      · exact ⟨k h.1, fun h' => h'.elim
          (fun h' => h.2 (interior_mono (hr01.trans interior_subset) h'))
          fun h' => s h.1 (interior_subset (hr02' h'))⟩
      · exact ⟨k' h.1, fun h' => h'.elim (fun h' => s (interior_subset (hr02 h')) h.1)
          fun h' => h.2 (interior_mono (hr01'.trans interior_subset) h')⟩
      · exact ⟨h.1, fun h' => h.2 (h'.imp (@hr02 x) (@hr02' x))⟩
    · rintro ⟨hx, hn⟩
      by_cases h : x ∈ interior (R 2 '' cube)
      · by_cases h' : x ∈ interior (R 1 '' cube)
        · exact .inl (.inl (.inl ⟨interior_subset h', fun e => hn (.inl e)⟩))
        · exact .inl (.inr (.inl ⟨interior_subset h, h'⟩))
      by_cases h₂ : x ∈ interior (R' 2 '' cube)
      · by_cases h' : x ∈ interior (R' 1 '' cube)
        · exact .inl (.inl (.inr ⟨interior_subset h', fun e => hn (.inr e)⟩))
        · exact .inl (.inr (.inr ⟨interior_subset h₂, h'⟩))
      exact .inr ⟨hx, fun e => e.elim h h₂⟩
  have hL0P : L (R 0) (R 1) ∪ L (R' 0) (R' 1) ∪ (L (R 1) (R 2) ∪ L (R' 1) (R' 2)) ∪ E ⊆ P := by
    rw [hLP, hPeq]
    exact sdiff_subset_sdiff_left hqQ
  have hv : ∀ {Y : Set (Fin 3 → ℝ)},
      Y ⊆ L (R 0) (R 1) ∪ L (R' 0) (R' 1) ∪ (L (R 1) (R 2) ∪ L (R' 1) (R' 2)) ∪ E →
      IsVolume Y (markLabel μ) (markVolume μ fun _ => []) := fun h => hvolP.mono (h.trans hL0P)
  -- the holes glued to the middle
  have hin : (WS.tensor WT).toPrebordism.IsPictured (L (R 0) (R 1) ∪ L (R' 0) (R' 1)) μ
      (tensorPlace (fun x => holePlace o (ψS.toHomeomorph x).1)
        fun x => holePlace o' (ψT.toHomeomorph x).1)
      (tensorPlace (fun x => R 1 (φS.toHomeomorph x).1)
        fun x => R' 1 (φT.toHomeomorph x).1) :=
    Prebordism.IsDrawn.tensor WS.hasEnds WT.hasEnds (hRL 0 (by norm_num)).volume
      (hRL' 0 (by norm_num)).volume
      (hWS.congr_places (fun x => hR0 _) fun _ => rfl)
      (hWT.congr_places (fun x => hR0' _) fun _ => rfl) hd0 tensorPlace_left tensorPlace_right
      tensorPlace_left tensorPlace_right
  have h₁ : ((WS.tensor WT).comp W).toPrebordism.IsPictured _ μ
      (tensorPlace (fun x => holePlace o (ψS.toHomeomorph x).1)
        fun x => holePlace o' (ψT.toHomeomorph x).1) fun x => Q 2 (φ.toHomeomorph x).1 :=
    Prebordism.IsDrawn.comp (WS.tensor WT).hasEnds W.hasEnds
      (hv (subset_union_left.trans subset_union_left))
      (hv (subset_union_right.trans subset_union_left)) (hv subset_union_right) hin
      (isPictured_cylinder_tensor (hv (subset_union_right.trans subset_union_left))
        ((hRL 1 (by norm_num)).isPictured φS) ((hRL' 1 (by norm_num)).isPictured φT) hd1)
      (hW.congr_places hevM hevN)
      (by
        rw [range_tensorPlace, range_sphere_place, range_sphere_place]
        rintro x ⟨h | h, h' | h'⟩
        · exact .inl ⟨h.1, h'.2⟩
        · exact absurd (hr23'.trans interior_subset h'.1)
            (disjoint_left.1 hdisj (hr13 h.1))
        · exact absurd (hr13' h.1) (disjoint_left.1 hdisj (hr23.trans interior_subset h'.1))
        · exact .inr ⟨h.1, h'.2⟩)
      (by
        rw [range_tensorPlace, range_sphere_place, range_sphere_place]
        rintro x ⟨h | h, h'⟩
        · exact .inl ⟨h.1, fun e => h'.2 (.inl e)⟩
        · exact .inr ⟨h.1, fun e => h'.2 (.inr e)⟩)
      (disjoint_left.2 fun x h h' => h.elim (fun h => h'.2 (.inl (hr12 h.1)))
        fun h => h'.2 (.inr (hr12' h.1)))
  rw [hLP] at h₁
  -- the outer end glued
  refine ⟨((WS.tensor WT).comp W).comp WN, ?_⟩
  have hall : Q 2 '' cube \ (interior (R 0 '' cube) ∪ interior (R' 0 '' cube)) ∪ L (Q 2) (Q 1) ∪
      L (Q 1) (Q 0) = P := by
    have hK1 : ∀ {x}, x ∈ interior (R 0 '' cube) ∪ interior (R' 0 '' cube) →
        x ∈ interior (Q 2 '' cube) := fun h => hKQ 2 (h.imp
          (fun h => hr3 (interior_subset h)) fun h => hr3' (interior_subset h))
    rw [hPeq]
    ext x
    constructor
    · rintro ((h | h) | h)
      · exact ⟨hqQ h.1, h.2⟩
      · exact ⟨hq10.trans interior_subset h.1, fun e => h.2 (hK1 e)⟩
      · exact ⟨h.1, fun e => h.2 (hq21 (interior_subset (hK1 e)))⟩
    · rintro ⟨hx, hn⟩
      by_cases h : x ∈ interior (Q 1 '' cube)
      · by_cases h' : x ∈ interior (Q 2 '' cube)
        · exact .inl (.inl ⟨interior_subset h', hn⟩)
        · exact .inl (.inr ⟨interior_subset h, h'⟩)
      · exact .inr ⟨hx, h⟩
  have h₂ := Prebordism.IsDrawn.comp ((WS.tensor WT).comp W).hasEnds WN.hasEnds
    (hvolP.mono (hPeq ▸ sdiff_subset_sdiff_left hqQ)) (hQL 1).volume (hQL 0).volume h₁
    ((hQL 1).isPictured φ) hWN
    (by
      rw [range_sphere_place]
      exact fun x h => ⟨h.1.1, h.2.2⟩)
    (by
      rw [range_sphere_place]
      exact fun x h => ⟨h.1.1, h.2.2⟩)
    (disjoint_left.2 fun x h h' => h'.2 (hq21 h.1))
  rw [← hQ0, ← hall]
  exact h₂

end DefectTQFT

end
