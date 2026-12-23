import Canon.DefectTQFT.Gray.DualPresentation
import Canon.Lemmas.DefectTQFT.Gray.Rigid.StraightSeat
import Canon.Lemmas.DefectTQFT.Gray.ZorroStraightening

/-!
# Triangulators are straight cubes with the bottom pulled straight

The chart of a triangulator is unspecified on the bottom. Since symmetries of the straight picture
are isotopic to the identity, its ball is pictured by parallel surfaces with the sphere at the
boundary, turned on the bottom by any homeomorphism of the square, fixed on the edges, that pulls
the diagram straight.

## Main results

* `DefectTQFT.DefectBordism.isPictured_of_straightening`: the normal form of a straightening
  ball.
* `DefectTQFT.DualPresentation.triangulatorBall_isPictured`: that of a triangulator.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

/-- Off the open square on the bottom nothing is turned. -/
theorem turnFace_eq_self {g : ℝ × ℝ → ℝ × ℝ}
    (hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → g p = p) {q : Fin 3 → ℝ}
    (hq : (q 0 ∉ Ioo 0 1 ∨ q 1 ∉ Ioo 0 1) ∨ q 2 ≠ 0) : turnFace false g q = q := by
  by_cases h2 : q 2 = 0
  · funext i
    fin_cases i <;> simp [turnFace, h2, hfix (q 0, q 1) (hq.resolve_right (not_not.2 h2))]
  · simp [turnFace, h2]

/-- A map turning the bottom by a homeomorphism that is fixed off the open square is an inverse
pair on each facet. -/
theorem facetPair_turnFace {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hθ : IsPiecewiseAffine θ)
    (hθ' : IsPiecewiseAffine θ.symm)
    (hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → θ p = p) (π : Fin 3 × Bool) :
    FacetPair π (turnFace false θ) (turnFace false θ.symm) := by
  have hfix' : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → θ.symm p = p := fun p hp =>
    θ.symm_apply_eq.2 (hfix p hp).symm
  have hinv : ∀ {g g' : ℝ × ℝ → ℝ × ℝ}, (∀ p, g' (g p) = p) →
      ∀ q, turnFace false g' (turnFace false g q) = q := fun {g g'} h q => by
    by_cases hq : q 2 = 0
    · funext i
      fin_cases i <;> simp [turnFace, hq, h]
    · simp [turnFace, hq]
  have key : ∀ {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}, IsPiecewiseAffine g →
      (∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → g p = p) →
      IsPiecewiseAffineOn (cubeFacet π) (turnFace false g) ∧
        ∀ r, MapsTo (turnFace false g) (cubeFacet π ∩ cubeFacet r) (cubeFacet r) := by
    intro g hg hgfix
    have still : ∀ q : Fin 3 → ℝ, q 0 ∉ Ioo 0 1 ∨ q 1 ∉ Ioo 0 1 → turnFace false g q = q :=
      fun q hq => turnFace_eq_self hgfix (.inl hq)
    refine ⟨?_, fun r q ⟨_, hq⟩ => ?_⟩
    · by_cases hπ : π = ((2 : Fin 3), false)
      · subst hπ
        refine IsPiecewiseAffineOn.congr
          (f := fun q => ![(g (q 0, q 1)).1, (g (q 0, q 1)).2, q 2])
          ((IsPiecewiseAffine.pi fun i => ?_).piecewiseAffineOn _) fun q hq => ?_
        · have h := hg.comp ((IsPiecewiseAffine.id.apply (0 : Fin 3)).prodMk
            (IsPiecewiseAffine.id.apply 1))
          fin_cases i
          exacts [IsPiecewiseAffine.fst.comp h, IsPiecewiseAffine.snd.comp h,
            IsPiecewiseAffine.id.apply 2]
        · have := hq.2
          simp_all [turnFace]
      · refine IsPiecewiseAffineOn.congr (IsPiecewiseAffine.id.piecewiseAffineOn _) fun q hq => ?_
        obtain ⟨i, c⟩ := π
        have := hq.2
        fin_cases i
        · exact still q (.inl (by cases c <;> simp_all))
        · exact still q (.inr (by cases c <;> simp_all))
        · cases c
          · exact absurd rfl hπ
          · simp_all [turnFace]
    · by_cases hin : q 0 ∈ Ioo (0 : ℝ) 1 ∧ q 1 ∈ Ioo (0 : ℝ) 1
      swap
      · rwa [still q (not_and_or.1 hin)]
      by_cases h2 : q 2 = 0
      swap
      · rwa [show turnFace false g q = q by simp [turnFace, h2]]
      obtain ⟨j, c⟩ := r
      have hj := hq.2
      fin_cases j
      · cases c <;> simp_all
      · cases c <;> simp_all
      · have hg01 : (g (q 0, q 1)).1 ∈ Ioo (0 : ℝ) 1 ∧ (g (q 0, q 1)).2 ∈ Ioo (0 : ℝ) 1 := by
          by_contra hn
          have e := g.injective (hgfix _ (not_and_or.1 hn))
          rw [e] at hn
          exact hn hin
        refine ⟨⟨fun i => ?_, fun i => ?_⟩, by simpa [turnFace, h2] using hj⟩ <;>
          fin_cases i <;>
          simp [turnFace, h2, hg01.1.1.le, hg01.1.2.le, hg01.2.1.le, hg01.2.2.le]
  exact ⟨(key hθ hfix).1, (key hθ' hfix').1, (key hθ hfix).2, (key hθ' hfix').2,
    fun q _ => hinv θ.symm_apply_apply q, fun q _ => hinv θ.apply_symm_apply q⟩

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
  (f : SurfaceWord A.data a b)

/-- A straightening ball over parallel surfaces is pictured with the sphere turned on the bottom by
any homeomorphism of the square, fixed on the edges, that pulls the strata straight. -/
theorem DefectBordism.isPictured_of_straightening {N : DefectObj D}
    {W : DefectBordism (DefectObj.empty D) N} {ν : (Fin 3 → ℝ) → Mark D.Label}
    {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)} {ψ : N.complex.PictureIso cubeBoundary ν n}
    (h : ∃ φ : W.complex.PictureIso (boxWithHoles ![1, 1, 1] []) (fun q => f.drawing (q 0))
        (fun _ => []),
      φ.IsStraighteningBoundary ψ W.outMap)
    {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hθ : IsPiecewiseAffine θ) (hθ' : IsPiecewiseAffine θ.symm)
    (hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → θ p = p)
    (hstr : ∀ p ∈ cubeBoundary, (f.drawing (turnFace false θ p 0)).stratum = (ν p).stratum)
    (ρ : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    W.toPrebordism.IsPictured {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} (fun q => f.drawing (q 0)) ρ
      fun x => turnFace false θ (ψ.toHomeomorph x).1 := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨e, e', he, hestr, huniq, helines⟩ := hφ.exists_seat
  have hbox : boxWithHoles ![1, 1, 1] [] = {q : Fin 3 → ℝ | ∀ i, q i ∈ Icc (0 : ℝ) 1} := by
    ext q
    simp [boxWithHoles, Fin.forall_fin_succ]
  obtain ⟨C, hC⟩ := φ.exists_spaceChart (SurfaceWord.isRegularPicture_straight f _).isTame
  have none_ : ∀ x : (DefectObj.empty D).complex.Space, False := fun x => by
    have := x.2.2.2.1
    simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at this
  -- the symmetry left on the straight picture
  let κ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun q => e (turnFace false θ.symm q)
  have hpair := fun π => (facetPair_turnFace hθ hθ' hfix π)
  have mem : ∀ {π q}, q ∈ cubeFacet π → turnFace false θ.symm q ∈ cubeFacet π := fun {π q} hq =>
    (hpair π).inv_mem π ⟨hq, hq⟩
  have hκ : ∀ π, FacetPair π κ fun q => turnFace false θ (e' q) := fun π =>
    { pa_map := (he π).pa_map.comp (hpair π).pa_inv fun q hq => mem hq
      pa_inv := (hpair π).pa_map.comp (he π).pa_inv fun q hq => (he π).inv_mem π ⟨hq, hq⟩
      map_mem := fun r q hq => (he π).map_mem r ⟨mem hq.1, mem hq.2⟩
      inv_mem := fun r q hq => (hpair π).map_mem r
        ⟨(he π).inv_mem π ⟨hq.1, hq.1⟩, (he π).inv_mem r hq⟩
      inv_map := fun q hq => by
        simp only [κ, (he π).inv_map _ (mem hq), (hpair π).map_inv q hq]
      map_inv := fun q hq => by
        simp only [κ, (hpair π).inv_map _ ((he π).inv_mem π ⟨hq, hq⟩), (he π).map_inv q hq] }
  have hσe : ∀ x, κ (turnFace false θ (ψ.toHomeomorph x).1) = e (ψ.toHomeomorph x).1 := fun x => by
    obtain ⟨π, hπ⟩ := mem_iUnion.1 (mem_cubeBoundary_iff_mem_cubeFrontier.1 (ψ.toHomeomorph x).2)
    simp only [κ, (hpair π).inv_map _ hπ]
  obtain ⟨δ₀, hδ₀, hδ₁, hdiag⟩ := SurfaceWord.exists_margin_straight f
  refine Prebordism.IsPictured.of_straightSeat f (κ := κ) ?_ hκ ?_ (fun p hp => ?_)
    (hdiag δ₀ le_rfl) hδ₀ (hδ₁.trans (by norm_num)) (fun x => ?_) fun x => (none_ x).elim
  · show W.toPrebordism.IsPictured _ _ ρ fun x => κ (turnFace false θ (ψ.toHomeomorph x).1)
    simp only [hσe]
    rw [← hbox]
    refine ⟨C, fun x => (none_ x).elim, fun x y hy => ?_⟩
    rw [hC]
    exact huniq x _ ⟨y, hy.trans (StratifiedComplex.markPoint_support _ _ _).symm, rfl⟩
  · intro k hk p hp p' hp' hl j hj
    have fixed : ∀ r ∈ cubeFacet (k.1.succ, k.2), turnFace false θ.symm r = r := fun r hr => by
      refine turnFace_eq_self (fun q hq => θ.symm_apply_eq.2 (hfix q hq).symm) ?_
      obtain ⟨i, c⟩ := k
      fin_cases i
      · refine .inl (.inr ?_)
        rw [show r 1 = _ from hr.2]
        cases c <;> norm_num
      · cases c
        · exact absurd rfl hk
        · refine .inr ?_
          rw [show r 2 = _ from hr.2]
          norm_num
    simp only [κ, fixed p hp, fixed p' hp']
    exact helines k hk p hp p' hp' hl j hj
  · obtain ⟨π, hπ⟩ := mem_iUnion.1 hp
    have hb := mem_cubeBoundary_iff_mem_cubeFrontier.2 (mem_iUnion.2 ⟨π, mem hπ⟩)
    show (f.drawing (e (turnFace false θ.symm p) 0)).stratum = _
    rw [hestr _ hb, ← hstr _ hb, (hpair π).map_inv p hπ]
  · obtain ⟨π, hπ⟩ := mem_iUnion.1 (mem_cubeBoundary_iff_mem_cubeFrontier.1 (ψ.toHomeomorph x).2)
    exact mem_iUnion.2 ⟨π, (hpair π).map_mem π ⟨hπ, hπ⟩⟩

/-- A triangulator is pictured by parallel surfaces with the sphere turned on the bottom by any
homeomorphism of the square, fixed on the edges, that pulls the strata of the Z straight. -/
theorem DualPresentation.triangulatorBall_isPictured (P : DualPresentation A)
    {θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hθ : IsPiecewiseAffine θ) (hθ' : IsPiecewiseAffine θ.symm)
    (hfix : ∀ p : ℝ × ℝ, p.1 ∉ Ioo 0 1 ∨ p.2 ∉ Ioo 0 1 → θ p = p)
    (hstr : ∀ p ∈ unitSquare, ((FoldedSequence.zorro f).drawing FoldedLabel.glyph p.1 p.2).stratum =
      ((FoldedSequence.straight f).drawing FoldedLabel.glyph (θ p).1 (θ p).2).stratum)
    (ρ : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    IsPicturedHom (P.triangulatorBall f).toHom {q | ∀ i, q i ∈ Icc (0 : ℝ) 1}
      (fun q => f.drawing (q 0)) ρ fun x => turnFace false θ
      ((P.sphereChart (FoldedSequence.zorro f) (FoldedSequence.straight f)).toHomeomorph x).1 := by
  have hstraight : productMark FoldedLabel.glyph (FoldedSequence.straight f) =
      fun q => f.drawing (q 0) := funext fun q => FoldedSequence.drawing_straight f _ _
  have h := P.triangulatorBall_isBall f
  rw [DefectBordism.IsStraighteningBall, hstraight] at h
  refine ⟨P.triangulatorBall f, rfl, DefectBordism.isPictured_of_straightening f
    h hθ hθ' hfix (fun p hp => ?_) ρ⟩
  simp only [sphereMark]
  by_cases h2 : p 2 = 0
  · have hz : turnFace false θ p 0 = (θ (p 0, p 1)).1 := by simp [turnFace, h2]
    rw [if_neg (by rw [h2]; norm_num), if_pos h2, hz,
      hstr (p 0, p 1) ⟨hp.1 0, hp.1 1⟩, FoldedSequence.drawing_straight]
  · rw [show turnFace false θ p = p by simp [turnFace, h2], if_neg h2]
    split_ifs
    · rw [FoldedSequence.drawing_straight]
    · rw [SurfaceWord.id_comp]
    · rw [SurfaceWord.comp_id]

end DefectTQFT

end
