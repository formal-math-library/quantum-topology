/-
Tracks that join symmetries of a decorated sphere to the identity.
-/
import Canon.Lemmas.DefectTQFT.Gray.Engine.SphereSymmetry
import Canon.Lemmas.DefectTQFT.Gray.Engine.ShellPush
import Canon.Lemmas.DefectTQFT.Gray.Engine.MarkVolume
import Canon.Lemmas.DefectTQFT.Gray.Engine.Flat

/-!
# Symmetries of a decorated sphere are joined to the identity

The boundary of a flat picture of the cube shows bulk on the two faces of the first coordinate
and strips on the four others, creases only at the levels between strips. A symmetry of this
diagram is the upper end of a track from the identity that keeps the marks, fixing the creases,
and, on the four marked faces, time and the lines of the first coordinate.

## Main definitions and results

* `DefectTQFT.IsSphereDiagram`, `DefectTQFT.IsSphereSymmetry.symm`.
* `DefectTQFT.exists_sphereTrack`.
-/

open Set

noncomputable section

universe u

namespace DefectTQFT

variable {L : Fin 4 → Type u} {e e' : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- On a marked face, a symmetry moves the levels by one increasing map. -/
theorem IsSphereSymmetry.exists_level (h : IsSphereSymmetry e e') (k : Fin 2 × Bool) :
    ∃ b : ℝ → ℝ, StrictMono b ∧
      ∀ q ∈ cubeFacet (k.1.succ, k.2), e q (levelCoord k) = b (q (levelCoord k)) := by
  obtain ⟨a, b, hab, he⟩ := h.exists_stripSymmetry (L := fun _ => PUnit.{1}) k
    (lab := fun _ => ⟨3, PUnit.unit⟩) (fun _ _ => rfl) fun _ _ _ => rfl
  exact ⟨b, hab.strictMono_snd, fun q hq => (he q hq).2⟩

/-- The inverse of a symmetry is one. -/
theorem IsSphereSymmetry.symm (h : IsSphereSymmetry e e') : IsSphereSymmetry e' e where
  facetPair π := ⟨(h.facetPair π).pa_inv, (h.facetPair π).pa_map, (h.facetPair π).inv_mem,
    (h.facetPair π).map_mem, (h.facetPair π).map_inv, (h.facetPair π).inv_map⟩
  lines k q hq q' hq' hj j h0 := by
    have hP := h.facetPair (k.1.succ, k.2)
    have hm := hP.inv_mem (k.1.succ, k.2) ⟨hq, hq⟩
    have hm' := hP.inv_mem (k.1.succ, k.2) ⟨hq', hq'⟩
    obtain ⟨b, hb, hbe⟩ := h.exists_level k
    have e1 := hbe _ hm
    have e2 := hbe _ hm'
    rw [hP.map_inv q hq] at e1
    rw [hP.map_inv q' hq'] at e2
    have el : e' q' (levelCoord k) = e' q (levelCoord k) :=
      hb.injective (by rw [← e1, ← e2]; exact hj _ (levelCoord_ne_zero k))
    rw [← facePoint_self hm', ← facePoint_self hm]
    simp [facePoint, h0, el]

/-- The boundary of a picture of the cube that is flat with margin `δ` shows constant bulk on
each face of the first coordinate and strips on the four others, with no crease inside a strip. -/
structure IsSphereDiagram (δ : ℝ) (μ : (Fin 3 → ℝ) → Mark L) : Prop where
  flat : IsFlat δ μ
  steady : IsSteady cubeBoundary μ
  bulk : ∀ (c : Bool), ∀ q ∈ cubeFacet ((0 : Fin 3), c), (μ q).stratum.1 = 3
  side : ∀ (c : Bool), ∀ q ∈ cubeFacet ((0 : Fin 3), c), ∀ q' ∈ cubeFacet ((0 : Fin 3), c),
    (μ q).stratum = (μ q').stratum
  strips : ∀ k : Fin 2 × Bool, ∃ (m : ℕ) (s : ℕ → ℝ) (N : ℕ → ℕ) (p : ℕ → ℕ → ℝ → ℝ),
    IsStrips (fun x t => (μ (cubeClamp (facePoint k x t))).stratum) m s N p ∧
      ∀ l < m, ∀ t ∈ Ioo (s l) (s (l + 1)), ∀ x c, μ (cubeClamp (facePoint k x t)) ≠ .crease c

variable {δ : ℝ} {μ : (Fin 3 → ℝ) → Mark L}

/-- Every point of the boundary is on a face of the first coordinate or on a marked face. -/
theorem exists_facet {p : Fin 3 → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (hd : cubeDepth p = 0) :
    (∃ c, p ∈ cubeFacet ((0 : Fin 3), c)) ∨
      ∃ k : Fin 2 × Bool, p ∈ cubeFacet (k.1.succ, k.2) := by
  obtain ⟨h01, i, hi⟩ := mem_cubeBoundary_iff.2 ⟨hp, hd⟩
  obtain ⟨c, hc⟩ : ∃ c : Bool, p i = if c then 1 else 0 := by
    rcases hi with hi | hi
    exacts [⟨false, hi⟩, ⟨true, hi⟩]
  cases i using Fin.cases with
  | zero => exact .inl ⟨c, h01, hc⟩
  | succ i => exact .inr ⟨(i, c), h01, hc⟩

/-- A symmetry of a sphere diagram is the upper end of a track from the identity, with inverse
track, that keeps the marks; on the marked faces it keeps time and moves the levels increasingly. -/
theorem exists_sphereTrack (hμ : IsSphereDiagram δ μ) (h : IsSphereSymmetry e e')
    (hkeep : ∀ p ∈ cubeFrontier (Fin 3), (μ (e p)).stratum = (μ p).stratum) :
    ∃ T T' : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ, IsTrack T ∧ IsTrack T' ∧
      ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → cubeDepth p = 0 →
        T (p, 0) = (p, 0) ∧ T (p, 1) = (e p, 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, T (T' (p, s)) = (p, s) ∧ T' (T (p, s)) = (p, s) ∧
          μ (T (p, s)).1 = μ p) ∧
        ∀ k : Fin 2 × Bool, p ∈ cubeFacet (k.1.succ, k.2) →
          ∃ b : ℝ → ℝ, IsPiecewiseAffine b ∧ StrictMono b ∧ (∀ t, t ≤ 0 ∨ 1 ≤ t → b t = t) ∧
            (∀ q ∈ cubeFacet (k.1.succ, k.2), e q (levelCoord k) = b (q (levelCoord k))) ∧
            ∀ s ∈ Icc (0 : ℝ) 1, (T (p, s)).2 = s ∧
              (T (p, s)).1 (levelCoord k) = levelBlend b ![p (levelCoord k), s] := by
  classical
  set d : Fin 2 × Bool → ℝ → ℝ → Σ i, L i :=
    fun k x t => (μ (cubeClamp (facePoint k x t))).stratum
  have hstrip : ∀ k, ∃ (a : ℝ × ℝ → ℝ) (b : ℝ → ℝ), IsStripSymmetry (d k) a b ∧
      ∀ q ∈ cubeFacet (k.1.succ, k.2),
        e q 0 = a (q 0, q (levelCoord k)) ∧ e q (levelCoord k) = b (q (levelCoord k)) := fun k =>
    h.exists_stripSymmetry k (lab := fun q => (μ (cubeClamp q)).stratum)
      (fun q hq => by
        rw [cubeClamp_of_mem ((h.facetPair _).map_mem _ ⟨hq, hq⟩).1, cubeClamp_of_mem hq.1]
        exact hkeep q (mem_iUnion.2 ⟨_, hq⟩))
      fun x t _ => congrArg (fun v => (μ v).stratum) (funext fun j => by
        simp only [cubeClamp, facePoint]
        split_ifs <;> grind)
  choose a b hab habe using hstrip
  have hA : ∀ k, ∃ A : ℝ × (Fin 2 → ℝ) → ℝ, IsFacePath (a k) (b k) A ∧
      ∀ x f, f 0 ∈ Icc (0 : ℝ) 1 → d k (A (x, f)) (levelBlend (b k) f) = d k x (f 0) := fun k => by
    obtain ⟨m, s, N, p, hs, -⟩ := hμ.strips k
    exact exists_strip_isotopy hs (hab k)
  choose A hA hAd using hA
  obtain ⟨F, F', hF, hF', hFc, hF'c, h1, h2, hend, hmark⟩ :=
    exists_sphere_isotopy h.facetPair hA habe
  -- time as the last coordinate
  set up : (Fin 3 → ℝ) × ℝ → Fin 4 → ℝ := fun z => Fin.snoc z.1 z.2
  set down : (Fin 4 → ℝ) → (Fin 3 → ℝ) × ℝ := fun q => (Fin.init q, q 3)
  have du : ∀ z, down (up z) = z := fun z => by
    simp only [down, up, Fin.init_snoc, show (3 : Fin 4) = Fin.last 3 from rfl, Fin.snoc_last]
  have ud : ∀ q, up (down q) = q := fun q => Fin.snoc_init_self q
  have upa : IsPiecewiseAffine up := IsPiecewiseAffine.pi fun l => by
    cases l using Fin.lastCases with
    | last => simpa [up, -Fin.reduceLast] using IsPiecewiseAffine.snd
    | cast i => simpa [up] using IsPiecewiseAffine.fst.apply i
  have downa : IsPiecewiseAffine down :=
    (IsPiecewiseAffine.pi (E := Fin 4 → ℝ) (f := fun q (i : Fin 3) => q i.castSucc)
      fun i => IsPiecewiseAffine.id.apply i.castSucc).prodMk (IsPiecewiseAffine.id.apply 3)
  have upmem : ∀ {p : Fin 3 → ℝ}, (∀ i, p i ∈ Icc (0 : ℝ) 1) → ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      up (p, s) ∈ Icc (0 : Fin 4 → ℝ) 1 := fun {p} hp {s} hs => by
    constructor <;> intro l <;> cases l using Fin.lastCases with
    | last => simpa [up] using (by first | exact hs.1 | exact hs.2)
    | cast i => simpa [up] using (by first | exact (hp i).1 | exact (hp i).2)
  have track : ∀ G : (Fin 4 → ℝ) → Fin 4 → ℝ, IsPiecewiseAffine G → IsCubeMap G →
      IsTrack fun z => down (G (up z)) := fun G hG hGc =>
    ⟨downa.comp (hG.comp upa), fun p hp _ s hs => by
      have hq := upmem hp hs
      refine ⟨fun i => ⟨⟨(hGc.mapsTo hq).1 _, (hGc.mapsTo hq).2 _⟩,
          fun h0 => hGc.face_zero _ hq i.castSucc (by simpa [up] using h0),
          fun h1 => hGc.face_one _ hq i.castSucc (by simpa [up] using h1)⟩,
        ⟨(hGc.mapsTo hq).1 _, (hGc.mapsTo hq).2 _⟩,
        fun h0 => hGc.face_zero _ hq 3 ((Fin.snoc_last (α := fun _ => ℝ) s p).trans h0),
        fun h1 => hGc.face_one _ hq 3 ((Fin.snoc_last (α := fun _ => ℝ) s p).trans h1)⟩⟩
  refine ⟨_, _, track F hF hFc, track F' hF' hF'c, fun p hp hd => ?_⟩
  have hpb : p ∈ cubeFrontier (Fin 3) := mem_cubeFrontier.2 (mem_cubeBoundary_iff.2 ⟨hp, hd⟩)
  have t0 : down (F (up (p, 0))) = (p, 0) := by
    simp only [up, (hend p hpb).1]; exact du (p, 0)
  -- what the track does on a marked face
  have onface : ∀ k : Fin 2 × Bool, p ∈ cubeFacet (k.1.succ, k.2) → ∀ s ∈ Icc (0 : ℝ) 1,
      (down (F (up (p, s)))).1 = facePoint k (A k (p 0, ![p (levelCoord k), s]))
          (levelBlend (b k) ![p (levelCoord k), s]) ∧ (down (F (up (p, s)))).2 = s := by
    intro k hk s hs
    have hq := upmem hp hs
    have hmk : up (p, s) ∈ cubeFacet (markedFacet k) :=
      ⟨hq, (Fin.snoc_castSucc (α := fun _ => ℝ) s p k.1.succ).trans hk.2⟩
    obtain ⟨r1, r2, r3⟩ := hmark k _ hmk
    have hup0 : up (p, s) 0 = p 0 := Fin.snoc_castSucc (α := fun _ => ℝ) s p 0
    have hupj : up (p, s) (levelCoord k).castSucc = p (levelCoord k) :=
      Fin.snoc_castSucc (α := fun _ => ℝ) s p (levelCoord k)
    have hup3 : up (p, s) 3 = s := Fin.snoc_last (α := fun _ => ℝ) s p
    rw [hup0, hupj, hup3] at r1
    rw [hupj, hup3] at r2
    rw [hup3] at r3
    refine ⟨?_, r3⟩
    have hm : (down (F (up (p, s)))).1 ∈ cubeFacet (k.1.succ, k.2) := by
      refine ⟨⟨fun i => (hFc.mapsTo hq).1 _, fun i => (hFc.mapsTo hq).2 _⟩, ?_⟩
      show F (up (p, s)) k.1.succ.castSucc = if k.2 then 1 else 0
      have h3 : up (p, s) k.1.succ.castSucc = if k.2 then 1 else 0 := hmk.2
      obtain ⟨i, c⟩ := k
      cases c
      · simpa using hFc.face_zero _ hq _ (by simpa using h3)
      · simpa using hFc.face_one _ hq _ (by simpa using h3)
    rw [← facePoint_self hm, ← r1, ← r2]
    rfl
  have hstr : ∀ s ∈ Icc (0 : ℝ) 1, (μ (down (F (up (p, s)))).1).stratum = (μ p).stratum := by
    intro s hs
    rcases exists_facet hp hd with ⟨c, hc⟩ | ⟨k, hk⟩
    · refine hμ.side c _ ?_ _ hc
      have hq := upmem hp hs
      refine ⟨⟨fun i => (hFc.mapsTo hq).1 _, fun i => (hFc.mapsTo hq).2 _⟩, ?_⟩
      have h3 : up (p, s) (0 : Fin 3).castSucc = if c then 1 else 0 := by
        simpa [up, cubeFacet] using hc.2
      show F (up (p, s)) (0 : Fin 3).castSucc = if c then 1 else 0
      cases c
      · simpa using hFc.face_zero _ hq _ (by simpa using h3)
      · simpa using hFc.face_one _ hq _ (by simpa using h3)
    · have hm := hAd k (p 0) ![p (levelCoord k), s] (by simpa using hp (levelCoord k))
      simp only [d, Matrix.cons_val_zero, facePoint_self hk, cubeClamp_of_mem hk.1] at hm
      rw [← (onface k hk s hs).1] at hm
      rwa [cubeClamp_of_mem] at hm
      exact ⟨fun i => (hFc.mapsTo (upmem hp hs)).1 _, fun i => (hFc.mapsTo (upmem hp hs)).2 _⟩
  refine ⟨t0, ?_, fun s hs => ⟨?_, ?_, ?_⟩, fun k hk => ⟨b k, (hA k).pa_snd,
    (hA k).strictMono_snd, (hA k).snd_outside, fun q hq => (habe k q hq).2,
    fun s hs => ⟨(onface k hk s hs).2, by rw [(onface k hk s hs).1, facePoint_level]⟩⟩⟩
  · simp only [up, (hend p hpb).2]; exact du (e p, 1)
  · simp only [ud, h2]; exact du _
  · simp only [ud, h1]; exact du _
  · -- creases lie at levels, where the track moves no special point
    have fixed : ∀ c r, r ∈ Icc (0 : ℝ) 1 →
        (μ p = .crease c ∨ μ (down (F (up (p, r)))).1 = .crease c) →
        (down (F (up (p, r)))).1 = p := by
      intro c r hr hor
      have h2 : (μ p).stratum.1 = 2 := by
        rcases hor with h | h
        · rw [h]; rfl
        · rw [← hstr r hr, h]; rfl
      rcases exists_facet hp hd with ⟨d', hd'⟩ | ⟨k, hk⟩
      · have := hμ.bulk d' p hd'
        rw [h2] at this
        exact absurd this (by decide : (2 : Fin 4) ≠ 3)
      obtain ⟨m, t, N, q, hs', hcr⟩ := hμ.strips k
      obtain ⟨e1, -⟩ := onface k hk r hr
      set f : Fin 2 → ℝ := ![p (levelCoord k), r]
      have hpl : p (levelCoord k) ∈ Icc (0 : ℝ) 1 := hp _
      have hmm := strictMono_levelBlend (hA k).strictMono_snd r
      have hb01 : levelBlend (b k) f ∈ Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset hpl
        ⟨((hA k).snd_outside 0 (.inl le_rfl)).symm.le.trans ((hA k).strictMono_snd.monotone hpl.1),
          ((hA k).strictMono_snd.monotone hpl.2).trans ((hA k).snd_outside 1 (.inr le_rfl)).le⟩
        (blend_mem_uIcc _ _ _ _)
      have fix_level : ∀ i ≤ m, levelBlend (b k) ![t i, r] = t i := fun i hi => by
        simp [levelBlend, hs'.snd_level (hab k) hi, blend_self]
      obtain ⟨i, hi, e⟩ : ∃ i ≤ m, p (levelCoord k) = t i := by
        rcases hor with h | h
        · rcases hs'.exists_level_or_mem hpl m le_rfl (hpl.2.trans hs'.level_last.ge) with
            ⟨i, hi, e⟩ | ⟨i, hi, e⟩
          · exact ⟨i, hi, e⟩
          · refine absurd h ?_
            have := hcr i hi _ e (p 0) c
            rwa [facePoint_self hk, cubeClamp_of_mem hk.1] at this
        · rcases hs'.exists_level_or_mem hb01 m le_rfl (hb01.2.trans hs'.level_last.ge) with
            ⟨i, hi, e⟩ | ⟨i, hi, e⟩
          · refine ⟨i, hi, hmm.injective ?_⟩
            rw [fix_level i hi]
            exact e
          · refine absurd h ?_
            have := hcr i hi _ e (A k (p 0, f)) c
            rw [← e1, cubeClamp_of_mem] at this
            · exact this
            · exact ⟨fun j => (hFc.mapsTo (upmem hp hr)).1 _,
                fun j => (hFc.mapsTo (upmem hp hr)).2 _⟩
      have hlev : levelBlend (b k) f = t i := by simp only [f]; rw [e]; exact fix_level i hi
      have hfix : A k (p 0, f) = p 0 := by
        refine eq_self_of_mapsTo_finite ((hA k).strictMono_fst f)
          (hs'.finite_special i hi) (fun y hy => ?_) ?_
        · have h := hAd k y f hpl
          rw [hlev, show f 0 = t i from e] at h
          show (d k (A k (y, f)) (t i)).1 ≠ 3
          rw [h]
          exact hy
        · show (μ (cubeClamp (facePoint k (p 0) (t i)))).stratum.1 ≠ 3
          rw [← e, facePoint_self hk, cubeClamp_of_mem hk.1, h2]
          decide
      rw [e1, hfix, hlev, ← e, facePoint_self hk]
    by_cases hc : ∃ c, μ p = .crease c
    · obtain ⟨c, hc⟩ := hc
      exact congrArg μ (fixed c s hs (.inl hc))
    refine (hμ.steady.eq_of_isPreconnected (σ := (μ p).stratum)
      (K := (fun r => (down (F (up (p, r)))).1) '' Icc 0 1) (isPreconnected_Icc.image _
        (continuous_fst.comp ((downa.comp (hF.comp upa)).continuous.comp
          (continuous_const.prodMk continuous_id))).continuousOn) ?_ ?_ ?_
      ⟨s, hs, rfl⟩ ⟨0, left_mem_Icc.2 zero_le_one, congrArg Prod.fst t0⟩)
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨hm, -⟩ := (track F hF hFc).mem p hp hd r hr
      obtain ⟨-, i, hi⟩ := mem_cubeBoundary_iff.2 ⟨hp, hd⟩
      exact ⟨fun j => (hm j).1, i, hi.imp (hm i).2.1 (hm i).2.2⟩
    · rintro _ ⟨r, hr, rfl⟩
      exact hstr r hr
    · rintro _ ⟨r, hr, rfl⟩ c h
      exact hc ⟨c, fixed c r hr (.inr h) ▸ h⟩

end DefectTQFT
