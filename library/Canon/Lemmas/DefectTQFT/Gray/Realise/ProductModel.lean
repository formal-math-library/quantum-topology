/-
Local models of pictures that are products near a point.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.KeepsMarks
import Canon.Lemmas.DefectTQFT.Gray.Engine.SqueezeBox
import Canon.Lemmas.DefectTQFT.Gray.Frame.Triangular
import Canon.Lemmas.DefectTQFT.Gray.Drawing.HeightSwitch
import Canon.Lemmas.DefectTQFT.Gray.Realise.ChartTransition
import Canon.Lemmas.DefectTQFT.Gray.Realise.Spheres
import Canon.Lemmas.DefectTQFT.Bord.CylinderValid
import Canon.Lemmas.DefectTQFT.Gray.Realise.PictureBordism

/-!
# Local models of products

Near a point at which a picture is, after a triangular change of coordinates, the cylinder over a
diagram, it is that of the cylinder on a decorated sphere of the diagram, read at a middle vertex
of the cylinder. So complexes with charts on the picture are modelled there.

## Main definitions and results

* `DefectTQFT.HasLocalModel μ p`.
* `DefectTQFT.hasLocalModel_of_keepsMarks`, `DefectTQFT.hasLocalModel_of_product`.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex Prebordism

variable {D : DefectData.{u} 3}

/-- Near `p` the marks are drawn by a complex on a neighbourhood of `p` that is modelled at a
vertex sitting at `p`. -/
def HasLocalModel (μ : (Fin 3 → ℝ) → Mark D.Label) (p : Fin 3 → ℝ) : Prop :=
  ∃ (Q : StratifiedComplex D.Label 0) (Y : Set (Fin 3 → ℝ)) (μ' : (Fin 3 → ℝ) → Mark D.Label)
    (C' : SpaceChart Q Y (markLabel μ') (markVolume μ' fun _ => [])) (w : ℕ) (qw : Q.Space),
    qw.1 = Pi.single w 1 ∧ (C'.toHomeomorph qw).1 = p ∧ Y ∈ 𝓝 p ∧
      SpaceChart.AgreeAt (markLabel μ) (markVolume μ fun _ => []) (markLabel μ')
        (markVolume μ' fun _ => []) p ∧ IsModelledAt D.adjacency Q w

/-- Pictures with the same marks near a point have the same drawings there. -/
theorem agreeAt_of_eventuallyEq {μ μ' : (Fin 3 → ℝ) → Mark D.Label} {p : Fin 3 → ℝ}
    (h : ∀ᶠ r in 𝓝 p, μ' r = μ r) :
    SpaceChart.AgreeAt (markLabel μ) (markVolume μ fun _ => []) (markLabel μ')
      (markVolume μ' fun _ => []) p := by
  refine ⟨{r | μ' r = μ r}, h, fun r hr => congrArg (fun m : Mark D.Label => some m.stratum) hr,
    fun k q hq => ?_⟩
  rcases k with _ | k
  · rfl
  simp only [markVolume]
  rw [show μ' (∑ a, ((k : ℝ) + 1)⁻¹ • q a) = μ (∑ a, ((k : ℝ) + 1)⁻¹ • q a) from
    hq _ ⟨fun _ => by positivity, by simp; field_simp⟩]

variable {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b}

/-- A picture that near a point shows a product carried along by a map that keeps the marks has a
local model there. -/
theorem hasLocalModel_of_keepsMarks (hglyph : glyph.IsLineOrFold) (Z : StepSequence G f g)
    {μ ν : (Fin 3 → ℝ) → Mark D.Label} {p : Fin 3 → ℝ} {T₀ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hT₀ : KeepsMarks T₀ univ (productMark glyph Z) ν)
    (hvol : IsVolume univ (markLabel ν) (markVolume ν fun _ => []))
    (hμ : ∀ᶠ r in 𝓝 p, μ r = ν r) :
    HasLocalModel μ p := by
  obtain ⟨η, hη, hη₄, hmargin⟩ := Z.exists_margin glyph
  have hZ : Z.HasMargin glyph η := hmargin η le_rfl
  -- squeeze the first two coordinates into the unit interval
  set M : ℝ := |T₀.symm p 0| + |T₀.symm p 1| + 2 with hM
  have hM0 : 0 < M := by positivity
  set k : ℝ := η / (2 * M)
  have hk : 0 < k := by positivity
  have hin : ∀ x : ℝ, |x| + 2 ≤ M → marginSqueeze η k x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    have hc : marginClamp η x ∈ Icc η (1 - η) :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hd : |x - marginClamp η x| ≤ M := by
      rw [abs_le]; constructor <;> linarith [hc.1, hc.2, abs_le.1 (le_refl |x|)]
    have hkd : |k * (x - marginClamp η x)| ≤ η / 2 := by
      rw [abs_mul, abs_of_pos hk]
      calc k * |x - marginClamp η x| ≤ k * M := mul_le_mul_of_nonneg_left hd hk.le
        _ = η / 2 := by simp only [k]; field_simp
    simp only [marginSqueeze, mem_Ioo]
    constructor <;> linarith [(abs_le.1 hkd).1, (abs_le.1 hkd).2, hc.1, hc.2]
  set x₀ := marginSqueeze η k (T₀.symm p 0)
  set x₁ := marginSqueeze η k (T₀.symm p 1)
  have h₀ : x₀ ∈ Ioo (0 : ℝ) 1 := hin _ (by simp only [hM]; linarith [abs_nonneg (T₀.symm p 1)])
  have h₁ : x₁ ∈ Ioo (0 : ℝ) 1 := hin _ (by simp only [hM]; linarith [abs_nonneg (T₀.symm p 0)])
  -- the margin of the shell
  set δ : ℝ := min (η / 2) (min (min x₀ (1 - x₀)) (min x₁ (1 - x₁)) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (half_pos (lt_min (lt_min h₀.1 (by linarith [h₀.2]))
    (lt_min h₁.1 (by linarith [h₁.2]))))
  have hδη : 2 * δ ≤ η := by
    linarith [min_le_left (η / 2) (min (min x₀ (1 - x₀)) (min x₁ (1 - x₁)) / 2)]
  have hδ₄ : δ ≤ 1 / 4 := by linarith
  have hδx : δ ≤ x₀ ∧ x₀ ≤ 1 - δ ∧ δ ≤ x₁ ∧ x₁ ≤ 1 - δ := by
    have h : δ ≤ min (min x₀ (1 - x₀)) (min x₁ (1 - x₁)) / 2 := min_le_right _ _
    have h' : δ ≤ min (min x₀ (1 - x₀)) (min x₁ (1 - x₁)) := by linarith
    simp only [le_min_iff] at h'
    exact ⟨h'.1.1, by linarith [h'.1.2], h'.2.1, by linarith [h'.2.2]⟩
  obtain ⟨H, H₁, H₂, hH⟩ := exists_axisMap
    (g := ![marginSqueeze η k, marginSqueeze η k, fun x => x + (δ / 2 - T₀.symm p 2)])
    (fun i => by
      fin_cases i <;> simp
      exacts [isPiecewiseAffine_marginSqueeze η k, isPiecewiseAffine_marginSqueeze η k,
        IsPiecewiseAffine.id.add (IsPiecewiseAffine.const _)])
    (fun i => by
      fin_cases i <;> simp
      exacts [strictMono_marginSqueeze hk, strictMono_marginSqueeze hk,
        fun x y h => add_lt_add_left h _])
    (fun i => by
      fin_cases i <;> simp
      exacts [surjective_marginSqueeze (by linarith) hk, surjective_marginSqueeze (by linarith) hk,
        fun y => ⟨y - (δ / 2 - T₀.symm p 2), sub_add_cancel y _⟩])
  have hHb : IsAxisBox H := ⟨H₁, H₂, _, fun i => by
    fin_cases i <;> simp
    exacts [strictMono_marginSqueeze hk, strictMono_marginSqueeze hk,
      fun x y h => add_lt_add_left h _], hH⟩
  set T := H.symm.trans T₀ with hT
  have hHZ : ∀ r, productMark glyph Z (H r) = productMark glyph Z r := fun r =>
    productMark_congr hZ (by simp [hH, marginClamp_marginSqueeze (show η ≤ 1 / 2 by linarith) hk])
      (by simp [hH, marginClamp_marginSqueeze (show η ≤ 1 / 2 by linarith) hk])
  -- a sphere with a vertex below the point
  set q₀ : Fin 3 → ℝ := ![x₀, x₁, 0] with hq₀
  have hq₀b : q₀ ∈ cubeBoundary := ⟨fun i => by
    fin_cases i <;> simp [hq₀]
    exacts [⟨h₀.1.le, h₀.2.le⟩, ⟨h₁.1.le, h₁.2.le⟩], 2, .inl rfl⟩
  obtain ⟨S, ψ, gP, hψ, v, hv, hgv⟩ := exists_sphere hglyph Z Z hq₀b
  set μZ := productMark glyph Z
  have hflat : IsFlat δ μZ := hZ.isFlat hδη
  have hbd : EqOn μZ (sphereMark glyph Z Z) cubeBoundary := fun q hq => by
    rw [← sphereMark_eq_heightSwitch (s := 1 / 2) hη.le (by linarith) hZ hZ hq (r := q) rfl rfl
      (fun h => by rw [h]; norm_num) fun h => by rw [h]; norm_num]
    exact (ite_self _).symm
  set B : Set (Fin 3 → ℝ) := {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ cubeDepth q ≤ δ}
  have hreg : IsRegularPicture μZ B :=
    (Z.isRegularPicture glyph hglyph.isLineOrTurn).mono (subset_univ _)
  obtain ⟨C, hC⟩ := Prebordism.exists_shell_chart (μ := μZ) ψ
    (isTame_sphereMark glyph hglyph.isLineOrTurn Z Z)
    (isRegularPicture_sphereMark glyph hglyph.isLineOrTurn Z Z).steady hδ0 hδ₄
    (fun q hq s _ => (hflat.shellMap_eq hδ0.le hδ₄ hq.1 s).trans (hbd hq)) hreg.isTame.isVolume
  -- pushed to the point
  have hkeep : KeepsMarks T B μZ ν :=
    ((IsTriangular.of_axisBox hHb).symm.keepsMarks fun q _ => by
      have := hHZ (H.symm q)
      rwa [H.apply_symm_apply, eq_comm] at this).trans hT₀ (mapsTo_univ _ _)
      hreg.isTame.isVolume (hvol.mono (subset_univ _))
  obtain ⟨C', hC'⟩ := C.exists_push T hkeep.isPiecewiseAffine hkeep.isPiecewiseAffine_symm rfl
    (lab' := markLabel ν) (vol' := markVolume ν fun _ => [])
    (fun q hq => congrArg some (hkeep.stratum_eq q hq)) (hvol.mono (subset_univ _))
    fun s l q _ hq h0 => hkeep.pos s l q
      (fun w hw => ⟨(hq w hw).1, Option.some_inj.1 (hq w hw).2.1, (hq w hw).2.2⟩) h0
  obtain ⟨x, hx⟩ : ∃ x : S.complex.Space, x.1 = (Pi.single v 1 : ℕ → ℝ) :=
    ⟨⟨(Pi.single v 1 : ℕ → ℝ), mem_points_of_mem_faces (s := {v}) hv
      (fun j => by by_cases h : j = v <;> simp [h])
      (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)⟩, rfl⟩
  have hsingle : markPoint (3 * · + 1) S.complex.vertexFinset x.1 = Pi.single (3 * v + 1) 1 := by
    funext j
    rw [markPoint, Finset.sum_filter, Finset.sum_eq_single_of_mem v (mem_vertexFinset.2 hv)
      fun u _ hu => by simp [hx, hu]]
    simp [hx, Pi.single_apply, eq_comm]
  obtain ⟨qw, hqw⟩ : ∃ y : (Prebordism.prism S.complex).Space,
      y.1 = (Pi.single (3 * v + 1) 1 : ℕ → ℝ) := by
    have hv' : (3 * v + 1) ∈ (Prebordism.prism S.complex).vertices :=
      DefectTQFT.mem_vertices_prism.2 (by rwa [show (3 * v + 1) / 3 = v by omega])
    exact ⟨⟨(Pi.single (3 * v + 1) 1 : ℕ → ℝ), mem_points_of_mem_faces (s := {3 * v + 1}) hv'
      (fun j => by by_cases h : j = 3 * v + 1 <;> simp [h])
      (fun j hj => Pi.single_eq_of_ne (by simpa using hj) _) (by simp)⟩, rfl⟩
  have hmid : (C.toHomeomorph qw).1 = ![x₀, x₁, δ / 2] := by
    rw [hC 1 one_le_two x qw (hqw.trans hsingle.symm), hψ, evalAt_single_point gP x hx, hgv]
    have hs : shellPush δ ((1 : ℕ) / 2) = δ / 2 := by
      rw [shellPush_of_mem ⟨by norm_num, by norm_num⟩]; norm_num; ring
    funext i
    show shellCoord (shellPush δ ((1 : ℕ) / 2)) (q₀ i) = _
    rw [hs]
    fin_cases i
    · simpa [hq₀] using shellCoord_of_mem (c := δ / 2) (x := x₀)
        ⟨by linarith [hδx.1], by linarith [hδx.2.1]⟩
    · simpa [hq₀] using shellCoord_of_mem (c := δ / 2) (x := x₁)
        ⟨by linarith [hδx.2.2.1], by linarith [hδx.2.2.2]⟩
    · simpa [hq₀] using shellCoord_zero (c := δ / 2) (by linarith)
  have hTp : T ![x₀, x₁, δ / 2] = p := by
    rw [hT, Homeomorph.trans_apply, ← T₀.eq_symm_apply, H.symm_apply_eq]
    funext i
    rw [hH]
    fin_cases i <;> simp [x₀, x₁]
  refine ⟨_, T '' B, ν, C', 3 * v + 1, qw, hqw, by rw [hC', hmid, hTp], ?_,
    agreeAt_of_eventuallyEq ?_, isModelledAt_cylinder S hv⟩
  · have hd : B ∈ 𝓝 (![x₀, x₁, δ / 2] : Fin 3 → ℝ) := by
      have hcoord : ∀ᶠ r in 𝓝 (![x₀, x₁, δ / 2] : Fin 3 → ℝ),
          (∀ i, r i ∈ Ioo (0 : ℝ) 1) ∧ r 2 < δ := by
        refine (eventually_all.2 fun i => ((continuous_apply i).tendsto _).eventually
          (isOpen_Ioo.mem_nhds ?_)).and (((continuous_apply 2).tendsto _).eventually
            (eventually_lt_nhds (by simpa using hδ0)))
        fin_cases i <;> simp
        exacts [h₀, h₁, ⟨by linarith, by linarith⟩]
      filter_upwards [hcoord] with r hr
      refine ⟨fun i => Ioo_subset_Icc_self (hr.1 i), ?_⟩
      exact (cubeDepth_le r 2).trans ((min_le_left _ _).trans hr.2.le)
    rw [← hTp]
    exact T.isOpenMap.image_mem_nhds hd
  · filter_upwards [hμ] with r hr
    exact hr.symm

/-- A picture that near a point is a product read along a triangular map has a local model
there. -/
theorem hasLocalModel_of_product (hglyph : glyph.IsLineOrFold) (Z : StepSequence G f g)
    {μ : (Fin 3 → ℝ) → Mark D.Label} {p : Fin 3 → ℝ} {R : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hR : IsTriangular R) (hμ : ∀ᶠ r in 𝓝 p, μ r = productMark glyph Z (R r)) :
    HasLocalModel μ p := by
  have he : ∀ r, productMark glyph Z (R (R.symm r)) = productMark glyph Z r := fun r => by
    rw [R.apply_symm_apply]
  refine hasLocalModel_of_keepsMarks hglyph Z (hR.symm.keepsMarks fun r _ => he r) ?_ hμ
  have := (((Z.isRegularPicture glyph hglyph.isLineOrTurn).mono
    (subset_univ univ)).isBent.image_triangular hR.symm
    (μ' := fun r => productMark glyph Z (R r)) fun r _ => he r).isTame.isVolume
  rwa [image_univ_of_surjective R.symm.surjective] at this

end DefectTQFT
