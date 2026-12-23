/-
Changing the frame of a normal form.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.BallNormal

/-!
# Changing the frame of a normal form

A framed normal form is one along every frame, in every picture with the same marks on the part,
along which the picture pulls back to a sphere diagram of the same sphere. An axis map of space
carries normal forms along frames to such forms.

## Main results

* `DefectTQFT.IsFramedNormal.reframe`, `DefectTQFT.IsFrameNormal.axis`.
-/

noncomputable section

open Set CategoryTheory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {M N : DefectObj D} {f : M ⟶ N}
  {ψ : N.complex.Space → Fin 3 → ℝ} {ν : (Fin 3 → ℝ) → Mark D.Label} {lo hi : Fin 3 → ℝ}
  {G : (Fin 3 → ℝ) → Mark D.Label} {R : Set (Fin 3 → ℝ)} {π : M.complex.Space → Fin 3 → ℝ}

/-- A framed normal form is one along every frame along which a picture with the same marks on
the part is a sphere diagram with the same boundary. -/
theorem IsFramedNormal.reframe (h : IsFramedNormal f ψ ν lo hi G R π)
    {F' : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hF' : IsCellFrame F' lo hi)
    (hG : ∀ r, G (boxClamp lo hi r) = G r) (hR : ∀ r ∉ R, r ∈ Icc lo hi)
    (hπ : ∀ x, π x ∈ Icc lo hi) {G' : (Fin 3 → ℝ) → Mark D.Label} (e : EqOn G' G R) {δ : ℝ}
    (h0 : 0 < δ) (h1 : δ ≤ 1 / 4) (hd : IsSphereDiagram δ fun q => G' (F' q))
    (hbd : EqOn (fun q => G' (F' q)) ν cubeBoundary) :
    IsFrameNormal f ψ ν F' lo hi G' R π := by
  obtain ⟨F, hF, ⟨δ₀, hN⟩, eF⟩ := h
  obtain ⟨T, hT, hc, hc', hcl, hex, hin⟩ := hF.exists_map hF'
  have hmarks : ∀ q, G (F' (T q)) = G (F q) := fun q => by rw [← hG, hcl, hG]
  have hpart : ∀ q, F' (T q) ∈ R ↔ F q ∈ R := fun q => by
    by_cases h : F q ∈ Icc lo hi
    · rw [hex q h]
    · exact ⟨fun _ => by_contra fun h' => h (hR _ h'),
        fun _ => by_contra fun h' => h (hin q (hR _ h'))⟩
  have hcube : ∀ q, (∀ i, T q i ∈ Icc (0 : ℝ) 1) ↔ ∀ i, q i ∈ Icc (0 : ℝ) 1 := fun q => by
    constructor
    · intro hq i
      have := hc'.mapsTo ⟨fun j => (hq j).1, fun j => (hq j).2⟩
      rw [T.symm_apply_apply] at this
      exact ⟨this.1 i, this.2 i⟩
    · intro hq i
      have := hc.mapsTo ⟨fun j => (hq j).1, fun j => (hq j).2⟩
      exact ⟨this.1 i, this.2 i⟩
  obtain ⟨ε, hε, hεd⟩ := hF'.exists_depth
  set δ' := min δ (ε / 3)
  have h0' : 0 < δ' := lt_min h0 (by linarith)
  have h2 : 2 * δ' < ε := by linarith [min_le_right δ (ε / 3)]
  have hplace : ∀ x, F' (T (F.symm (π x))) = π x := fun x => by
    rw [hex _ (by rw [F.apply_symm_apply]; exact hπ x), F.apply_symm_apply]
  have himage : T '' {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ R} =
      {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F' q ∈ R} := by
    ext p
    constructor
    · rintro ⟨q, ⟨hq, hqR⟩, rfl⟩
      exact ⟨(hcube q).2 hq, (hpart q).2 hqR⟩
    · rintro ⟨hp, hpR⟩
      exact ⟨T.symm p, ⟨(hcube _).1 (by simpa using hp), (hpart _).1 (by simpa using hpR)⟩,
        T.apply_symm_apply p⟩
  obtain ⟨W, rfl, hW⟩ := hN.pictured
  have hn := W.isNormal_of_push (ν := fun q => G' (F' q)) (δ := δ') hW
    (hT.keepsMarks fun v hv => (e ((hpart v).2 hv.2)).trans (hmarks v)) himage
    (IsSphereSymmetry.of_cubeMap hT.isPiecewiseAffine hT.isPiecewiseAffine_symm hc hc'
      fun k q _ q' _ e => hT.apply_eq_of_line e)
    (fun _ => rfl) h0' ((min_le_left _ _).trans h1) (fun q hq => hq.1)
    (fun q hq hd' => ⟨hq, by_contra fun hn => by linarith [hεd q (hR _ hn)]⟩)
    ((hN.isRegular.comp_triangular hT.symm (fun q hq => by
      obtain ⟨r, hr, rfl⟩ := himage.symm.subset hq
      rwa [T.symm_apply_apply]) fun q hq => himage.subset ⟨_, hq, T.apply_symm_apply q⟩).congr
      fun q hq => by simp only [← hmarks (T.symm q), T.apply_symm_apply, e hq.2])
    (hd.mono h0'.le (min_le_left _ _) h1) (fun p hp => ?_) hN.mem_frontier fun x => ?_
  · refine ⟨hF', ⟨δ', ?_⟩, hbd⟩
    rwa [show (fun x => F'.symm (π x)) = fun x => T (F.symm (π x)) from
      funext fun x => by rw [Homeomorph.symm_apply_eq, hplace]]
  · have hb := mem_cubeBoundary_iff_mem_cubeFrontier.2 hp
    have hp' : F p ∈ R := (hN.frontier_subset hp).2
    exact congrArg Mark.stratum
      (((e ((hpart p).2 hp')).trans (hmarks p)).trans ((eF hb).trans (hbd hb).symm))
  · have hx : F' (T (F.symm (π x))) ∈ Icc lo hi := by rw [hplace]; exact hπ x
    exact ⟨fun i => ⟨(hF'.mem_Ioo hx i).1.le, (hF'.mem_Ioo hx i).2.le⟩, h2.le.trans (hεd _ hx)⟩

/-- A frame followed by an axis map of space is a frame around the image of the core. -/
theorem IsCellFrame.trans_axisBox {F A : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} (hF : IsCellFrame F lo hi)
    (hA : IsAxisBox A) {lo' hi' : Fin 3 → ℝ} (elo : A lo = lo') (ehi : A hi = hi') :
    IsCellFrame (F.trans A) lo' hi' := by
  obtain ⟨-, -, g, hg, hgq⟩ := id hA
  exact
    { toIsTriangular := hF.toIsTriangular.trans (.of_axisBox hA)
      apply_zero := fun q i hq => by simp [hgq, hF.apply_zero q i hq]
      apply_one := fun q i hq => by simp [hgq, hF.apply_one q i hq]
      zero_lt := fun i => by simpa [← elo, hgq] using hg i (hF.zero_lt i)
      lt_one := fun i => by simpa [← ehi, hgq] using hg i (hF.lt_one i)
      lo_lt := fun i => by simpa [← elo, ← ehi, hgq] using hg i (hF.lo_lt i) }

/-- An axis map of space carries a normal form along a frame, with the same marks in the cube. -/
theorem IsFrameNormal.axis {F A : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (h : IsFrameNormal f ψ ν F lo hi G R π) (hA : IsAxisBox A) {lo' hi' : Fin 3 → ℝ}
    (elo : A lo = lo') (ehi : A hi = hi') {G' : (Fin 3 → ℝ) → Mark D.Label}
    {R' : Set (Fin 3 → ℝ)} {π' : M.complex.Space → Fin 3 → ℝ} (hG : ∀ r, G' (A r) = G r)
    (hR : ∀ r, A r ∈ R' ↔ r ∈ R) (hπ : ∀ x, A (π x) = π' x) :
    IsFrameNormal f ψ ν (F.trans A) lo' hi' G' R' π' := by
  obtain ⟨hF, ⟨δ, hN⟩, hbd⟩ := h
  refine ⟨hF.trans_axisBox hA elo ehi, ⟨δ, ?_⟩, fun q hq => (hG _).trans (hbd hq)⟩
  rwa [show {q : Fin 3 → ℝ | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ (F.trans A) q ∈ R'} =
        {q | (∀ i, q i ∈ Icc (0 : ℝ) 1) ∧ F q ∈ R} from Set.ext fun q => and_congr_right' (hR _),
    show (fun x => (F.trans A).symm (π' x)) = fun x => F.symm (π x) from funext fun x => by
        rw [Homeomorph.symm_apply_eq, Homeomorph.trans_apply, F.apply_symm_apply, hπ],
    show (fun q => G' ((F.trans A) q)) = fun q => G (F q) from funext fun q => hG _]

end DefectTQFT

end
