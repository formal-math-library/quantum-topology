/-
Pictures at the banded points as tangles on the two sides of a cylinder.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.CylinderPictures
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.PreimageTangles
import Canon.Lemmas.Skein.Relative.Reparam
import Canon.Lemmas.WRT.PointStateSpace.Relabel
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalChart

/-!
# Tangles on the sides of a cylinder

Let the cylinder over a surface with banded points be cut into two parts.  Pictures at all the
points which keep above the holes, with the meridians of the holes beside them, are a tangle of
the first part, pictures which keep below and round the holes one of the second part, and
pictures which run through continue a tangle into the cylinder.

## Main results

* `GilmerMasbaum.disjoint_meridianBands_pictures`: the meridians avoid the pictures.
* `GilmerMasbaum.isTangle_upperPictures`: pictures above the holes and meridians.
* `GilmerMasbaum.isTangle_lowerPictures`: pictures below the holes.
* `GilmerMasbaum.isTangle_union_pictures`: a tangle continued by pictures.
-/

noncomputable section

open Set Function BordismB Manifold
open Canon.Skein.LineKink (Space)
open Canon.BHMVPlanar (slabMap)
open scoped Manifold ContDiff

namespace GilmerMasbaum

/-- A flat picture lies in the window. -/
theorem IsFlatPicture.subset_pictureWindow {m n : ℕ} {S : Set (ℝ × ℝ)} {N M : ℕ}
    {b : Fin N → ℝ × ℝ → ℝ × ℝ} {a : Fin M → ℝ × ℝ → ℝ × ℝ} (h : IsFlatPicture m n S b a) :
    Skein.bandSet b ∪ Skein.arcSet a ⊆ pictureWindow := fun z hz => by
  obtain ⟨h1, h2⟩ := abs_lt.1 (h.over_interval z hz)
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rcases hz with ⟨j, s, t, ht, rfl⟩ | ⟨j, s, t, h0, h3, ht, rfl⟩
  · exact (interior_subset (h.param.2.1 j s t ht) : b j (s, t) ∈ pictureRegion)
  · exact (h.param.2.2.2.2.2.2.1 j (s, t) ⟨⟨h0, h3⟩, abs_le.1 ht⟩).1

variable {S : ExtendedSurface} (P : WRT.BandedPoints S)

/-- Cables of no strands. -/
theorem strandCount_recolour_zero : (P.recolour fun _ => 0).strandCount = 0 := Finset.sum_const_zero

/-- Pictures which end at the incoming end only, with closed bands beside them, are a tangle
there. -/
theorem isTangle_cylinder_inCollar {θ : Fin P.count → ℝ → ℝ} {κ : ℝ}
    (hθ : ∀ i, IsPictureLevels (θ i) κ) (c' : Fin P.count → ℕ) {N M : Fin P.count → ℕ}
    {b : ∀ i, Fin (N i) → ℝ × ℝ → ℝ × ℝ} {a : ∀ i, Fin (M i) → ℝ × ℝ → ℝ × ℝ}
    {S₀ : Fin P.count → Set (ℝ × ℝ)} (h : ∀ i, IsFlatPicture 0 (c' i) (S₀ i) (b i) (a i))
    {k : ℕ} {b₀ : Fin k → ℝ × ℝ → (cylinder S.surface).carrier}
    (hb₀ : Skein.IsBandFamily (𝓡∂ (2 + 1)) b₀)
    (hi₀ : ∀ j s t, |t| ≤ 1 → (𝓡∂ (2 + 1)).IsInteriorPoint (b₀ j (s, t)))
    (hd : ∀ i, Disjoint (Skein.bandSet b₀)
      (pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i)))) :
    (P.recolour c').IsTangle (cylinder S.surface).inCollar (Skein.bandSet b₀ ∪
      ⋃ i, pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i))) := by
  obtain ⟨n, l, b', a', hp, hset, -, -, -, ⟨ε, hε, hend⟩, -⟩ :=
    exists_cylinderBands P hθ (fun _ => 0) c' h hb₀ hi₀ hd
  have h0 := strandCount_recolour_zero P
  have hrel := (Skein.Directed.IsRelLink.reindex ⟨n, l, b', a', hp, rfl⟩
    ((finCongr (Nat.zero_add _)).symm.trans (finCongr (by rw [h0]))) (ξ' := fun j t =>
      (cylinder S.surface).inCollar (halfLineMk 0, (P.recolour c').cable j (-t)))
    fun j t _ => ?_).comp_neg
  · rw [← hset]
    refine .of_inCollar ?_ hε fun q hq => (hend q hq).2
    simpa only [neg_neg] using hrel
  · rw [show ((finCongr (Nat.zero_add _)).symm.trans (finCongr (by rw [h0]))) j =
      Fin.natAdd (P.recolour fun _ => 0).strandCount j from Fin.ext (by simp [h0]),
      Fin.append_right]

/-- Pictures which end at the outgoing end only are a tangle there. -/
theorem isTangle_cylinder_outCollar {θ : Fin P.count → ℝ → ℝ} {κ : ℝ}
    (hθ : ∀ i, IsPictureLevels (θ i) κ) (c : Fin P.count → ℕ) {N M : Fin P.count → ℕ}
    {b : ∀ i, Fin (N i) → ℝ × ℝ → ℝ × ℝ} {a : ∀ i, Fin (M i) → ℝ × ℝ → ℝ × ℝ}
    {S₀ : Fin P.count → Set (ℝ × ℝ)} (h : ∀ i, IsFlatPicture (c i) 0 (S₀ i) (b i) (a i)) :
    (P.recolour c).IsTangle (cylinder S.surface).outCollar
      (⋃ i, pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i))) := by
  obtain ⟨n, l, b', a', hp, hset, -, -, -, ⟨ε, hε, hend⟩, -⟩ :=
    exists_cylinderBands P hθ c (fun _ => 0) h (b₀ := fun j : Fin 0 => j.elim0)
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun j => j.elim0) fun i => disjoint_left.2 fun x ⟨j, _⟩ => j.elim0
  have he : Skein.bandSet (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
  rw [he, empty_union] at hset
  have h0 := strandCount_recolour_zero P
  refine .of_outCollar (Skein.Directed.IsRelLink.reindex ⟨n, l, b', a', hp, hset.symm⟩
    ((finCongr (Nat.add_zero _)).symm.trans (finCongr (by rw [h0]))) fun j t _ => ?_) hε
    fun q hq => hset ▸ (hend q hq).1
  rw [show ((finCongr (Nat.add_zero _)).symm.trans (finCongr (by rw [h0]))) j =
    Fin.castAdd (P.recolour fun _ => 0).strandCount j from Fin.ext (by simp), Fin.append_left]

variable {T : ExtendedSurface} {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
  {i₁ : D.toBordismB.carrier → (cylinder S.surface).carrier}
  {i₂ : C.toBordismB.carrier → (cylinder S.surface).carrier}
  {Φ : Fin P.count → Space → (cylinder S.surface).carrier}
  {θ τ : Fin P.count → ℝ → ℝ} {G : ℝ × ℝ → ℝ × ℝ}

/-- **The meridians avoid pictures off the rims of their annuli.** -/
theorem disjoint_meridianBands_pictures (hθ : ∀ i, IsPictureLevels (θ i) 1)
    (hθτ : ∀ i, ∀ v ∈ Icc (-22 : ℝ) 22, θ i v = τ i v)
    (hpt : ∀ i j, ∀ z ∈ pictureWindow, ∀ p : Space, Φ j p = pictureChart P (θ i) i z →
      j = i ∧ p 0 = z.1 ∧ p 2 = 1 / 2 ∧ θ i z.2 = τ i (p 1))
    (hG : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → (G q).2 ∈ Ioo (-22 : ℝ) 22)
    {k : ℕ} {b₀ : Fin k → ℝ × ℝ → (cylinder S.surface).carrier}
    (hb₀ : Skein.bandSet b₀ ⊆ ⋃ i, Φ i ''
      (slabMap G '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5}))
    {i : Fin P.count} {Y : Set (ℝ × ℝ)} (hY : Y ⊆ pictureWindow)
    (hYG : Disjoint Y (G '' {q | |q.1| = 3 / 4 ∧ |q.2| ≤ 4 / 5})) :
    Disjoint (Skein.bandSet b₀) (pictureChart P (θ i) i '' Y) := by
  refine disjoint_left.2 fun x hx hxY => ?_
  obtain ⟨z, hz, rfl⟩ := hxY
  obtain ⟨j, _, ⟨q, ⟨hq, hq1⟩, rfl⟩, he⟩ := mem_iUnion.1 (hb₀ hx)
  obtain ⟨rfl, h0, h2, hlev⟩ := hpt i j z (hY hz) _ he
  rw [Canon.BHMVPlanar.slabMap_two] at h2
  have hq2 : q 2 = 0 := by linarith
  have hq0 : |q 0| = 3 / 4 := by
    rw [← Real.sqrt_sq_eq_abs, show q 0 ^ 2 = (3 / 4) ^ 2 by rw [hq2] at hq; linarith,
      Real.sqrt_sq (by norm_num)]
  obtain ⟨l1, l2⟩ := hG (q 0, q 1) (by rw [hq0]; norm_num)
  rw [Canon.BHMVPlanar.slabMap_one,
    ← hθτ j (G (q 0, q 1)).2 ⟨l1.le, l2.le⟩] at hlev
  have hv : z.2 = (G (q 0, q 1)).2 :=
    (hθ j).bounds.2.2.1.injOn (hY hz).2 ⟨by linarith, by linarith⟩ hlev
  refine disjoint_left.1 hYG hz ⟨(q 0, q 1), ⟨hq0, hq1⟩, Prod.ext ?_ hv.symm⟩
  rw [← h0, Canon.BHMVPlanar.slabMap_zero]

/-- **Pictures above the holes and meridians** are a tangle of the first part. -/
theorem isTangle_upperPictures (hDC : D.IsGluing C
      (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) i₁ i₂)
    (hθ : ∀ i, IsPictureLevels (θ i) 1) (hθτ : ∀ i, ∀ v ∈ Icc (-22 : ℝ) 22, θ i v = τ i v)
    (hpt : ∀ i j, ∀ z ∈ pictureWindow, ∀ p : Space, Φ j p = pictureChart P (θ i) i z →
      j = i ∧ p 0 = z.1 ∧ p 2 = 1 / 2 ∧ θ i z.2 = τ i (p 1))
    (hDside : ∀ i, ∀ p : Space,
      ((p 0 - 3) ^ 2 + p 1 ^ 2 ≤ 1 ∨ p 2 ≤ 0 ∨ 1 ≤ p 2 ∨ 11 / 2 ≤ p 1) → Φ i p ∉ range i₂)
    (hstem : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ z : (cylinder S.surface).carrier,
      (cylinderDiffeomorph S.surface z).2 = P.interval i s →
        ((cylinderDiffeomorph S.surface z).1 : ℝ) ≤ τ i (11 / 2) → z ∉ range i₂)
    (hG : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → (G q).2 ∈ Ioo (-22 : ℝ) 22)
    (hGb : ∀ q : ℝ × ℝ, 1 / 2 ≤ |q.1| → |q.1| ≤ 1 →
      ((G q).1 - 3) ^ 2 + (G q).2 ^ 2 < 1 ∨ 11 / 2 ≤ (G q).2)
    {k : ℕ} {b₀ : Fin k → ℝ × ℝ → (cylinder S.surface).carrier}
    (hb₀ : Skein.IsBandFamily (𝓡∂ (2 + 1)) b₀)
    (hi₀ : ∀ j u t, |t| ≤ 1 → (𝓡∂ (2 + 1)).IsInteriorPoint (b₀ j (u, t)))
    (hsub : Skein.bandSet b₀ ⊆ ⋃ i, Φ i ''
      (slabMap G '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5}))
    (c' : Fin P.count → ℕ) {N M : Fin P.count → ℕ} {b : ∀ i, Fin (N i) → ℝ × ℝ → ℝ × ℝ}
    {a : ∀ i, Fin (M i) → ℝ × ℝ → ℝ × ℝ} {S₀ : Fin P.count → Set (ℝ × ℝ)}
    (h : ∀ i, IsFlatPicture 0 (c' i) (S₀ i) (b i) (a i))
    (hU : ∀ i, Skein.bandSet (b i) ∪ Skein.arcSet (a i) ⊆
      {z | 11 / 2 < z.2} \ G '' {q | |q.1| = 3 / 4 ∧ |q.2| ≤ 4 / 5}) :
    let L := Skein.bandSet b₀ ∪
      ⋃ i, pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i))
    (P.recolour c').IsTangle D.toBordismB.inCollar (i₁ ⁻¹' L) ∧ i₁ '' (i₁ ⁻¹' L) = L := by
  intro L
  have hg : BordismB.IsGluing D.toBordismB C.toBordismB (cylinder S.surface) i₁ i₂ := hDC.1
  have hL := isTangle_cylinder_inCollar P hθ c' h hb₀ hi₀ fun i =>
    disjoint_meridianBands_pictures P hθ hθτ hpt hG hsub (h i).subset_pictureWindow
      (disjoint_left.2 fun z hz hz' => (hU i hz).2 hz')
  have hside : ∀ z ∈ L, z ∉ range i₂ := by
    rintro x (hx | hx)
    · obtain ⟨i, _, ⟨q, ⟨hq, hq1⟩, rfl⟩, rfl⟩ := mem_iUnion.1 (hsub hx)
      refine hDside i _ ?_
      rw [Canon.BHMVPlanar.slabMap_zero, Canon.BHMVPlanar.slabMap_one,
        Canon.BHMVPlanar.slabMap_two]
      have hq0 : |q 0| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (q 2)])
      rcases le_or_gt (1 / 2) |q 0| with h' | h'
      · rcases hGb (q 0, q 1) h' hq0 with h'' | h''
        exacts [Or.inl h''.le, Or.inr (Or.inr (Or.inr h''))]
      · rcases le_or_gt (1 / 4) (q 2) with h4 | h4
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        rcases le_or_gt (q 2) (-(1 / 4)) with h5 | h5
        · exact Or.inr (Or.inl (by linarith))
        exfalso
        obtain ⟨h6, h7⟩ := abs_lt.1 h'
        nlinarith
    · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
      have hzw := (h i).subset_pictureWindow hz
      obtain ⟨h1, h2⟩ := pictureChart_coords (hθ i) i (P := P) hzw.2
      refine hstem i _ (window_arg_mem hzw.1) _ h2 ?_
      rw [h1, ← hθτ i _ ⟨by norm_num, by norm_num⟩]
      exact (hθ i).bounds.2.2.1.antitoneOn ⟨by norm_num, by norm_num⟩ hzw.2 (hU i hz).1.le
  exact ⟨isTangle_preimage_inCollar (P.recolour c') hg hL hside,
    image_preimage_eq_of_subset fun z hz =>
      ((hg.range_union.ge (mem_univ z)).resolve_right (hside z hz))⟩

/-- **Pictures below the holes** are a tangle of the second part. -/
theorem isTangle_lowerPictures (hDC : D.IsGluing C
      (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) i₁ i₂)
    (hθ : ∀ i, IsPictureLevels (θ i) 1) (hθτ : ∀ i, ∀ v ∈ Icc (-22 : ℝ) 22, θ i v = τ i v)
    (hflat : ∀ i, ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22,
      Φ i !₂[z.1, z.2, 1 / 2] = pictureChart P (θ i) i z)
    {d : ℝ} (hd : d ≤ 1 / 20)
    (hCside : ∀ i, ∀ p : Space, p 2 ∈ Icc d (1 - d) → |p 0 - 3| ≤ 3 / 2 → p 1 ≤ 3 / 2 →
      1 + d ≤ (p 0 - 3) ^ 2 + p 1 ^ 2 → Φ i p ∉ range i₁)
    (hstem : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ z : (cylinder S.surface).carrier,
      (cylinderDiffeomorph S.surface z).2 = P.interval i s →
        τ i (-(3 / 2)) ≤ ((cylinderDiffeomorph S.surface z).1 : ℝ) → z ∉ range i₁)
    (c : Fin P.count → ℕ) {N M : Fin P.count → ℕ} {b : ∀ i, Fin (N i) → ℝ × ℝ → ℝ × ℝ}
    {a : ∀ i, Fin (M i) → ℝ × ℝ → ℝ × ℝ} {S₀ : Fin P.count → Set (ℝ × ℝ)}
    (h : ∀ i, IsFlatPicture (c i) 0 (S₀ i) (b i) (a i))
    (hU : ∀ i, Skein.bandSet (b i) ∪ Skein.arcSet (a i) ⊆
      {z | z.2 < 3 / 2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + z.2 ^ 2}) :
    let L := ⋃ i, pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i))
    (P.recolour c).IsTangle C.toBordismB.outCollar (i₂ ⁻¹' L) ∧ i₂ '' (i₂ ⁻¹' L) = L := by
  intro L
  have hg : BordismB.IsGluing D.toBordismB C.toBordismB (cylinder S.surface) i₁ i₂ := hDC.1
  have hL := isTangle_cylinder_outCollar P hθ c h
  have hside : ∀ z ∈ L, z ∉ range i₁ := by
    intro x hx
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
    have hzw := (h i).subset_pictureWindow hz
    obtain ⟨hz1, hz2⟩ := hU i hz
    rcases le_or_gt z.2 (-(3 / 2)) with hlow | hlow
    · obtain ⟨h1, h2⟩ := pictureChart_coords (hθ i) i (P := P) hzw.2
      refine hstem i _ (window_arg_mem hzw.1) _ h2 ?_
      rw [h1, ← hθτ i _ ⟨by norm_num, by norm_num⟩]
      exact (hθ i).bounds.2.2.1.antitoneOn hzw.2 ⟨by norm_num, by norm_num⟩ hlow
    · rw [← hflat i z ⟨hzw.1, by linarith, by linarith⟩]
      exact hCside i _ ⟨by simp; linarith, by simp; linarith⟩
        (by simpa using abs_le.2 ⟨by linarith [hzw.1.1], by linarith [hzw.1.2]⟩)
        (by simp; linarith) (by simp; linarith)
  exact ⟨isTangle_preimage_outCollar (P.recolour c) hg hL hside,
    image_preimage_eq_of_subset fun z hz =>
      ((hg.range_union.ge (mem_univ z)).resolve_left (hside z hz))⟩

/-- **A tangle continued by pictures which run through** is a tangle. -/
theorem isTangle_union_pictures (hθ : ∀ i, IsPictureLevels (θ i) 1) (c c' : Fin P.count → ℕ)
    {N M : Fin P.count → ℕ} {b : ∀ i, Fin (N i) → ℝ × ℝ → ℝ × ℝ}
    {a : ∀ i, Fin (M i) → ℝ × ℝ → ℝ × ℝ} {S₀ : Fin P.count → Set (ℝ × ℝ)}
    (h : ∀ i, IsFlatPicture (c i) (c' i) (S₀ i) (b i) (a i))
    (F : WRT.PointFilling (P.recolour c')) (WZ : ExtendedBordismB F.1.1 S)
    {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → WZ.toBordismB.carrier}
    (hj : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      WZ j₁ j₂) :
    (P.recolour c).IsTangle WZ.toBordismB.outCollar (j₁ '' F.2.2.1 ∪
      j₂ '' ⋃ i, pictureChart P (θ i) i '' (Skein.bandSet (b i) ∪ Skein.arcSet (a i))) := by
  obtain ⟨n, l, b', a', hp, hset, -, -, -, ⟨ε, hε, hend⟩, -⟩ :=
    exists_cylinderBands P hθ c c' h (b₀ := fun j : Fin 0 => j.elim0)
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun j => j.elim0) fun i => disjoint_left.2 fun x ⟨j, _⟩ => j.elim0
  have he : Skein.bandSet (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
  rw [he, empty_union] at hset
  exact WRT.BandedPoints.IsTangle.union_through (P := P.recolour c') (Q := P.recolour c)
    hj.1 F.2.2.2 ⟨n, l, b', a', hp, hset.symm⟩ hε (fun q hq => hset ▸ (hend q hq).2) hε
    (fun q hq => hset ▸ (hend q hq).1)

end GilmerMasbaum

end
