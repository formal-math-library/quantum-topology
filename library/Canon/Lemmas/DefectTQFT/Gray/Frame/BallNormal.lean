/-
Balls with holes as framed normal forms.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Framed
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereNormal

/-!
# Balls with holes as framed normal forms

A ball with holes in a picture that only sees the nearest point of a core around the holes is a
framed normal form, with the holes at their places in the box, for every frame along which the
picture pulls back to a sphere diagram of the sphere outside.

## Main results

* `DefectTQFT.IsSphereSymmetry.comp`.
* `DefectTQFT.DefectBordism.isFrameNormal_of_isPictured`: any number of holes.
* `DefectTQFT.DefectBordism.IsBallWithHoles.isFrameNormal`: two holes.
-/

noncomputable section

open Set CategoryTheory

namespace DefectTQFT

universe u

/-- The part of space outside the open inner cubes at the corners of a list. -/
def holesComplement (holes : List (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {q | ∀ o ∈ holes, ∃ i, q i - o i ≤ 1 / 4 ∨ 3 / 4 ≤ q i - o i}

section Regular

variable {L : Fin 4 → Type u} {μ : (Fin 3 → ℝ) → Mark L} {X S : Set (Fin 3 → ℝ)}

/-- The composite of two symmetries of the sphere is one. -/
theorem IsSphereSymmetry.comp {d d' e e' : (Fin 3 → ℝ) → Fin 3 → ℝ} (hd : IsSphereSymmetry d d')
    (he : IsSphereSymmetry e e') :
    IsSphereSymmetry (fun q => d (e q)) fun q => e' (d' q) where
  facetPair π := by
    have h₁ := he.facetPair π
    have h₂ := hd.facetPair π
    refine ⟨h₂.pa_map.comp h₁.pa_map fun q hq => h₁.map_mem π ⟨hq, hq⟩,
      h₁.pa_inv.comp h₂.pa_inv fun q hq => h₂.inv_mem π ⟨hq, hq⟩,
      fun r q hq => h₂.map_mem r ⟨h₁.map_mem π ⟨hq.1, hq.1⟩, h₁.map_mem r hq⟩,
      fun r q hq => h₁.inv_mem r ⟨h₂.inv_mem π ⟨hq.1, hq.1⟩, h₂.inv_mem r hq⟩,
      fun q hq => ?_, fun q hq => ?_⟩
    · rw [h₂.inv_map _ (h₁.map_mem π ⟨hq, hq⟩), h₁.inv_map q hq]
    · rw [h₁.map_inv _ (h₂.inv_mem π ⟨hq, hq⟩), h₂.map_inv q hq]
  lines k q hq q' hq' e :=
    hd.lines k _ ((he.facetPair _).map_mem _ ⟨hq, hq⟩) _ ((he.facetPair _).map_mem _ ⟨hq', hq'⟩)
      (he.lines k q hq q' hq' e)

/-- A sphere diagram keeps being one for a smaller margin. -/
theorem IsSphereDiagram.mono {δ δ' : ℝ} (h : IsSphereDiagram δ μ) (h0 : 0 ≤ δ') (hle : δ' ≤ δ)
    (h1 : δ ≤ 1 / 4) : IsSphereDiagram δ' μ :=
  ⟨h.flat.mono h0 hle h1, h.steady, h.bulk, h.side, h.strips⟩

end Regular

variable {D : DefectData.{u} 3} {M N S T : DefectObj D} {μ νN νS νT : (Fin 3 → ℝ) → Mark D.Label}
  {nN nS nT : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- The points around a hole in a core box lie in that box. -/
theorem holePlace_mem_Icc {lo hi o q : Fin 3 → ℝ}
    (h : ∀ i, lo i ≤ o i + 1 / 4 ∧ o i + 3 / 4 ≤ hi i) (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) :
    holePlace o q ∈ Icc lo hi :=
  ⟨fun i => by simp only [holePlace]; linarith [(h i).1, (hq i).1],
    fun i => by simp only [holePlace]; linarith [(h i).2, (hq i).2]⟩

/-- A bordism pictured in a box less some inner cubes, with its outgoing end at a symmetry of the
sphere outside, is a framed normal form along every frame around the holes along which its picture
pulls back to a sphere diagram of that sphere. -/
theorem DefectBordism.isFrameNormal_of_isPictured {W : DefectBordism M N} {size : Fin 3 → ℝ}
    {holes : List (Fin 3 → ℝ)} {ψ : N.complex.PictureIso cubeBoundary νN nN}
    {π : M.complex.Space → Fin 3 → ℝ} {e e' : (Fin 3 → ℝ) → Fin 3 → ℝ} (he : IsSphereSymmetry e e')
    (hstr : ∀ p ∈ cubeBoundary, (μ fun i => size i * e p i).stratum = (νN p).stratum)
    (hW : W.toPrebordism.IsPictured (boxWithHoles size holes) μ π
      fun x i => size i * e (ψ.toHomeomorph x).1 i)
    (hμ : IsBentPicture μ (boxWithHoles size holes)) {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    {lo hi : Fin 3 → ℝ} (hF : IsCellFrame F lo hi) (hlo : ∀ i, 0 < lo i)
    (hhi : ∀ i, hi i < size i)
    (hholes : ∀ p ∈ holes, ∀ i, lo i ≤ p i + 1 / 4 ∧ p i + 3 / 4 ≤ hi i)
    (hπ : ∀ x, π x ∈ Icc lo hi) (hG : ∀ r, μ (boxClamp lo hi r) = μ r) {δ : ℝ} (h0 : 0 < δ)
    (h1 : δ ≤ 1 / 4) (hd : IsSphereDiagram δ fun q => μ (F q))
    (hbd : EqOn (fun q => μ (F q)) νN cubeBoundary) :
    IsFrameNormal W.toHom (fun x => (ψ.toHomeomorph x).1) νN F lo hi μ (holesComplement holes)
      π := by
  have hsz : ∀ i, 0 < size i := fun i => (hlo i).trans ((hF.lo_lt i).trans (hhi i))
  set R := holesComplement holes
  have hR : ∀ r ∉ R, r ∈ Icc lo hi := fun r hr => by
    simp only [R, holesComplement, mem_ofPred_eq, not_forall, not_exists, not_or, not_le] at hr
    obtain ⟨p, hp, hr⟩ := hr
    exact ⟨fun i => by linarith [(hholes p hp i).1, (hr i).1],
      fun i => by linarith [(hholes p hp i).2, (hr i).2]⟩
  -- the box, scaled to the cube and carried into the frame
  obtain ⟨s, s1, s2, hs⟩ := exists_axisMap (g := fun i x => size i * x)
    (fun i => IsPiecewiseAffine.id.const_mul _) (fun i => strictMono_mul_left_of_pos (hsz i))
    fun i y => ⟨(size i)⁻¹ * y, by
      show size i * ((size i)⁻¹ * y) = y
      rw [← mul_assoc, mul_inv_cancel₀ (hsz i).ne', one_mul]⟩
  have hsA : IsAxisBox s := ⟨s1, s2, _, fun i => strictMono_mul_left_of_pos (hsz i), hs⟩
  have hsF : IsCellFrame s lo hi :=
    { toIsTriangular := .of_axisBox hsA
      apply_zero := fun q i hq => by simp [hs, hq]
      apply_one := fun q i hq => by simp [hs, hq]
      zero_lt := fun i => by simpa [hs] using hlo i
      lt_one := fun i => by simpa [hs] using hhi i
      lo_lt := hF.lo_lt }
  obtain ⟨A, hA, hc, hc', hcl, hex, hin⟩ := hsF.exists_map hF
  set Φ := s.symm.trans A
  have hΦ : IsTriangular Φ := hsF.toIsTriangular.symm.trans hA
  have hs' : ∀ v, s (s.symm v) = v := s.apply_symm_apply
  have hmarks : ∀ v, μ (F (Φ v)) = μ v := fun v => by
    rw [← hG, show Φ v = A (s.symm v) from rfl, hcl, hG, hs']
  have hcore : ∀ v ∈ Icc lo hi, F (Φ v) = v := fun v hv => by
    rw [show Φ v = A (s.symm v) from rfl, hex _ (by rwa [hs']), hs']
  have hreg' : ∀ v, F (Φ v) ∈ R ↔ v ∈ R := fun v => by
    by_cases hv : v ∈ Icc lo hi
    · rw [hcore v hv]
    · exact ⟨fun _ => by_contra fun hn => hv (hR _ hn), fun _ => by_contra fun hn =>
        hv (hs' v ▸ hin (s.symm v) (hR _ hn))⟩
  have hcube : ∀ v, (∀ i, v i ∈ Icc 0 (size i)) ↔ ∀ i, Φ v i ∈ Icc (0 : ℝ) 1 := fun v => by
    have e : ∀ i, v i = size i * s.symm v i := fun i => by rw [← hs, hs']
    constructor
    · intro hv i
      have hm := hc.mapsTo (x := s.symm v) ⟨fun j => ?_, fun j => ?_⟩
      · exact ⟨hm.1 i, hm.2 i⟩
      · exact nonneg_of_mul_nonneg_right (e j ▸ (hv j).1) (hsz j)
      · exact le_of_mul_le_mul_left ((mul_one (size j)).symm ▸ e j ▸ (hv j).2) (hsz j)
    · intro hv i
      have hm := hc'.mapsTo (x := Φ v) ⟨fun j => (hv j).1, fun j => (hv j).2⟩
      rw [show A.symm (Φ v) = s.symm v from A.symm_apply_apply _] at hm
      rw [e i]
      exact ⟨mul_nonneg (hsz i).le (hm.1 i), mul_le_of_le_one_right (hsz i).le (hm.2 i)⟩
  -- the margin
  obtain ⟨ε, hε, hεd⟩ := hF.exists_depth
  set δ' := min δ (ε / 3)
  have h0' : 0 < δ' := lt_min h0 (by linarith)
  have h2 : 2 * δ' < ε := by linarith [min_le_right δ (ε / 3)]
  have hsym := (IsSphereSymmetry.of_cubeMap hA.isPiecewiseAffine hA.isPiecewiseAffine_symm hc hc'
    fun k q _ q' _ e => hA.apply_eq_of_line e).comp he
  have hT : ∀ p, Φ (fun i => size i * e p i) = A (e p) := fun p => by
    show A (s.symm _) = _
    congr 1
    rw [Homeomorph.symm_apply_eq]
    funext i
    rw [hs]
  have hY : {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ R} =
      Φ '' boxWithHoles size holes := by
    ext q
    constructor
    · rintro ⟨hq, hqR⟩
      refine ⟨Φ.symm q, ⟨(hcube _).2 (by simpa using hq), (hreg' _).1 (by simpa using hqR)⟩,
        Φ.apply_symm_apply q⟩
    · rintro ⟨v, ⟨hv, hvR⟩, rfl⟩
      exact ⟨(hcube v).1 hv, (hreg' v).2 hvR⟩
  have hn := DefectBordism.isNormal_of_push (W := W) hW (ν := fun q => μ (F q)) (δ := δ')
    (hΦ.keepsMarks fun v _ => hmarks v) rfl hsym (fun x => hT _) h0'
    ((min_le_left _ _).trans h1) (fun q hq => (hY.symm.subset hq).1)
    (fun q hq hd' => hY.subset ⟨hq, by_contra fun hn => by linarith [hεd q (hR _ hn)]⟩)
    (hμ.comp_triangular hΦ.symm (S := Φ '' boxWithHoles size holes) (fun q hq => by
      obtain ⟨v, hv, rfl⟩ := hq
      rwa [Φ.symm_apply_apply]) (Φ.image_eq_preimage_symm _).superset |>.congr fun q hq => by
        obtain ⟨v, hv, rfl⟩ := hq
        simp only [Φ.symm_apply_apply, hmarks])
    (hd.mono h0'.le (min_le_left _ _) h1) (fun p hp => ?_)
    (fun x => mem_cubeBoundary_iff_mem_cubeFrontier.1 (ψ.toHomeomorph x).2) fun x => ?_
  · refine ⟨hF, ⟨δ', ?_⟩, hbd⟩
    have eρ : (fun x => Φ (π x)) = fun x => F.symm (π x) := funext fun x => by
      rw [Homeomorph.eq_symm_apply, hcore _ (hπ x)]
    rw [hY, ← eρ]
    exact hn
  · have hb := mem_cubeBoundary_iff_mem_cubeFrontier.2 hp
    show (μ (F (A (e p)))).stratum = (μ (F p)).stratum
    rw [show μ (F p) = νN p from hbd hb, ← hT, hmarks, hstr p hb]
  · have hx : F (Φ (π x)) ∈ Icc lo hi := by rw [hcore _ (hπ x)]; exact hπ x
    exact ⟨fun i => ⟨(hF.mem_Ioo hx i).1.le, (hF.mem_Ioo hx i).2.le⟩, h2.le.trans (hεd _ hx)⟩

/-- A ball with two holes is a framed normal form along every frame around its holes along which
its picture pulls back to a sphere diagram of the sphere outside. -/
theorem DefectBordism.IsBallWithHoles.isFrameNormal {W : DefectBordism (S.tensor T) N}
    {size : Fin 3 → ℝ} {ψ : N.complex.PictureIso cubeBoundary νN nN}
    {ψS : S.complex.PictureIso cubeBoundary νS nS} {o : Fin 3 → ℝ}
    {ψT : T.complex.PictureIso cubeBoundary νT nT} {o' : Fin 3 → ℝ}
    (h : W.IsBallWithHoles μ size ψ ψS o ψT o')
    (hreg : IsRegularPicture μ (boxWithHoles size [o, o'])) {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    {lo hi : Fin 3 → ℝ} (hF : IsCellFrame F lo hi) (hlo : ∀ i, 0 < lo i)
    (hhi : ∀ i, hi i < size i)
    (hholes : ∀ p ∈ [o, o'], ∀ i, lo i ≤ p i + 1 / 4 ∧ p i + 3 / 4 ≤ hi i)
    (hG : ∀ r, μ (boxClamp lo hi r) = μ r) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 4)
    (hd : IsSphereDiagram δ fun q => μ (F q)) (hbd : EqOn (fun q => μ (F q)) νN cubeBoundary) :
    IsFrameNormal W.toHom (fun x => (ψ.toHomeomorph x).1) νN F lo hi μ (holesComplement [o, o'])
      (tensorPlace (fun x => holePlace o (ψS.toHomeomorph x).1)
        fun x => holePlace o' (ψT.toHomeomorph x).1) := by
  obtain ⟨e, e', he, hstr, hW⟩ := h.exists_isPictured
    (fun i => (hlo i).trans ((hF.lo_lt i).trans (hhi i))) hreg.isTame
  refine isFrameNormal_of_isPictured he hstr hW hreg.isBent hF hlo hhi hholes (fun x => ?_) hG h0 h1
    hd hbd
  rcases exists_tensor_point S T x with ⟨y, hy⟩ | ⟨y, hy⟩
  · rw [tensorPlace_left y x hy]
    exact holePlace_mem_Icc (hholes o (by simp)) (ψS.toHomeomorph y).2.1
  · rw [tensorPlace_right y x hy]
    exact holePlace_mem_Icc (hholes o' (by simp)) (ψT.toHomeomorph y).2.1

end DefectTQFT

end
