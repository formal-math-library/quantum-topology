import Canon.Lemmas.ComplementaryLemmas.EtaEssential.BoxCollapse
import Canon.Lemmas.ComplementaryLemmas.EtaEssential.HopfDisc
import Canon.Lemmas.ComplementaryLemmas.EtaEssential.ProjectivePlaneClass

/-!
# No suspension of the Hopf map is null-homotopic

A null-homotopy of the suspension of the Hopf map by a cube extends the suspension of the line at
infinity to a map of the suspended projective plane to a sphere.  It takes the fundamental class of
the sphere to a class with nonzero second Steenrod square, although the cohomology of the sphere in
this degree vanishes.
-/

open AlgebraicTopology OnePoint Function Kirby Topology
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.EtaEssential

/-- A class of degree two of the plane that vanishes on the Riemann sphere at infinity is zero. -/
theorem injective_map_infinityPoint : Injective (relativeCohomology.map (ZMod 2) (ZMod 2) 2
    infinityPoint (Set.mapsTo_empty _ (∅ : Set ProjectivePlane))) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  choose y hy using exists_infinityPoint_eq_line
  have he : IsEmbedding infinityPoint :=
    (infinityPoint.continuous.isClosedEmbedding injective_infinityPoint).isEmbedding
  have hyc : Continuous y := he.continuous_iff.2 ((ProjectivePlane.line
    ProjectivePlane.isLinePair_infinity).continuous.congr fun n => (hy n).symm)
  refine eq_zero_of_map_line_eq_zero c ?_
  have e : infinityPoint.comp ⟨y, hyc⟩ = ProjectivePlane.line ProjectivePlane.isLinePair_infinity :=
    ContinuousMap.ext hy
  refine (LinearMap.congr_fun (relativeCohomology.map_congr _ _ 2 (Set.mapsTo_empty _ _)
    (Set.mapsTo_empty _ _) e.symm) c).trans ?_
  rw [← relativeCohomology.map_map _ _ _ _ _ (Set.mapsTo_empty _ _) (Set.mapsTo_empty _ _), hc,
    map_zero]

/-- The map of the interval that stretches `[1/3, 2/3]`. -/
def stretch : C(I, I) :=
  ⟨fun s => Set.projIcc 0 1 zero_le_one (3 * (s : ℝ) - 1), continuous_projIcc.comp (by fun_prop)⟩

/-- It takes the first third to `0`. -/
theorem stretch_of_lt {s : I} (h : (s : ℝ) < 1 / 3) : stretch s = 0 :=
  Set.projIcc_of_le_left zero_le_one (by linarith)

/-- It takes the last third to `1`. -/
theorem stretch_of_gt {s : I} (h : 2 / 3 < (s : ℝ)) : stretch s = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

variable {X : Type} [TopologicalSpace X]

variable (X) in
/-- The stretching of the coordinates of a cube. -/
def stretchBox (k : ℕ) : C(X × (Fin k → I), X × (Fin k → I)) :=
  ⟨fun p => (p.1, fun i => stretch (p.2 i)), by fun_prop⟩

/-- The stretching is homotopic to the identity through maps of pairs. -/
theorem map_stretchBox (V : Set X) (k n : ℕ) :
    ∃ h : Set.MapsTo (stretchBox X k) (boxEnds V k) (boxEnds V k),
      relativeCohomology.map (ZMod 2) (ZMod 2) n (stretchBox X k) h = LinearMap.id := by
  have hI (r a b : I) : (1 - (r : ℝ)) * a + r * b ∈ I :=
    ⟨add_nonneg (mul_nonneg (sub_nonneg.2 r.2.2) a.2.1) (mul_nonneg r.2.1 b.2.1), by
      nlinarith [mul_le_mul_of_nonneg_left a.2.2 (sub_nonneg.2 r.2.2),
        mul_le_mul_of_nonneg_left b.2.2 r.2.1]⟩
  let H : C(I × (X × (Fin k → I)), X × (Fin k → I)) :=
    ⟨fun q => (q.2.1, fun i => ⟨_, hI q.1 (stretch (q.2.2 i)) (q.2.2 i)⟩), by fun_prop⟩
  have hH (r : I) (p) (hp : p ∈ boxEnds V k) : H (r, p) ∈ boxEnds V k := by
    refine hp.imp_right fun ⟨i, hi⟩ => ⟨i, hi.imp (fun h => ?_) fun h => ?_⟩
    · change (1 - (r : ℝ)) * stretch (p.2 i) + r * p.2 i < 1 / 3
      rw [stretch_of_lt h, Set.Icc.coe_zero]
      nlinarith [mul_le_mul_of_nonneg_right r.2.2 (p.2 i).2.1]
    · change 2 / 3 < (1 - (r : ℝ)) * stretch (p.2 i) + r * p.2 i
      rw [stretch_of_gt h, Set.Icc.coe_one]
      nlinarith [mul_nonneg (sub_nonneg.2 r.2.2) (sub_nonneg.2 (p.2 i).2.2)]
  have h0 (p) : H (0, p) = stretchBox X k p :=
    Prod.ext rfl (funext fun i => Subtype.ext (by simp [H, stretchBox]))
  have h1 (p) : H (1, p) = p := Prod.ext rfl (funext fun i => Subtype.ext (by simp [H]))
  have hs : Set.MapsTo (stretchBox X k) (boxEnds V k) (boxEnds V k) := fun p hp =>
    h0 p ▸ hH 0 p hp
  exact ⟨hs, (relativeCohomology.map_eq_of_homotopy (ZMod 2) (ZMod 2) n hs (Set.mapsTo_id _) H h0 h1
    hH).trans (relativeCohomology.map_id _ _ _ n _)⟩

/-- **No extension.** -/
theorem false_of_extension {k : ℕ} {T : Type} [TopologicalSpace T] [T2Space T]
    {κ : C(OnePoint ℂ × (Fin k → I), T)} {pt : T} (h : IsBoxCollapse κ pt)
    (F : C(ProjectivePlane × (Fin k → I), T)) (hF : ∀ y s, F (infinityPoint y, s) = κ (y, s))
    (hb : ∀ p s i, s i = 0 ∨ s i = 1 → F (p, s) = pt) : False := by
  have hV : IsOpen ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) := isOpen_compl_singleton
  obtain ⟨φ, hφ⟩ := exists_steenrodSq_two_ne_zero
  obtain ⟨c, hc⟩ := exists_map_id_eq_onePoint (relativeCohomology.map (ZMod 2) (ZMod 2) 2
    infinityPoint (Set.mapsTo_empty _ _) φ)
  have hm : Set.MapsTo κ (boxEnds ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) k)
    (κ '' IsBoxCollapse.core 0 k)ᶜ := (h.preimage_compl_image_core 0).ge
  obtain ⟨u, hu⟩ := (h.bijective_map 0 (2 + k) hm).2 (boxEquiv hV 2 k c)
  have hF' : Set.MapsTo (F.comp (stretchBox ProjectivePlane k))
      (boxEnds (∅ : Set ProjectivePlane) k) (κ '' IsBoxCollapse.core 0 k)ᶜ := by
    rintro p (hp | ⟨i, hi⟩)
    · exact hp.elim
    · rintro ⟨p', hp', e⟩
      exact h.ne_of_mem_core hp' (e.trans (hb _ _ i (hi.imp stretch_of_lt stretch_of_gt)))
  have key : relativeCohomology.map (ZMod 2) (ZMod 2) (2 + k) _ hF' u =
      boxEquiv isOpen_empty 2 k φ := by
    obtain ⟨b, hb'⟩ := (boxEquiv isOpen_empty 2 k).surjective
      (relativeCohomology.map (ZMod 2) (ZMod 2) (2 + k) _ hF' u)
    have h1 := map_boxEquiv isOpen_empty isOpen_empty (Set.mapsTo_empty infinityPoint _) 2 b k
    rw [hb'] at h1
    rw [← hb']
    refine congrArg (boxEquiv isOpen_empty 2 k) (injective_map_infinityPoint
      ((boxEquiv isOpen_empty 2 k).injective (h1.symm.trans ?_)))
    obtain ⟨hs, es⟩ := map_stretchBox ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ)) k (2 + k)
    have h2 := map_boxEquiv isOpen_empty hV (f := .id _) (Set.mapsTo_empty _ _) 2 c k
    have h3 := LinearMap.congr_fun es (boxEquiv hV 2 k c)
    rw [LinearMap.id_apply] at h3
    rw [← hc, ← h2, ← h3, ← hu, relativeCohomology.map_map _ _ _ _ _ _ _ _ (hm.comp hs)]
    have g1 : Set.MapsTo ((F.comp (stretchBox ProjectivePlane k)).comp (infinityPoint.prodMap
      (.id (Fin k → I)))) (boxEnds ∅ k) (κ '' IsBoxCollapse.core 0 k)ᶜ :=
        hF'.comp (mapsTo_boxEnds (Set.mapsTo_empty infinityPoint ∅) k)
    have g2 : Set.MapsTo ((κ.comp (stretchBox (OnePoint ℂ) k)).comp ((ContinuousMap.id
      (OnePoint ℂ)).prodMap (.id (Fin k → I)))) (boxEnds ∅ k) (κ '' IsBoxCollapse.core 0 k)ᶜ :=
        (hm.comp hs).comp (mapsTo_boxEnds (f := .id _) (Set.mapsTo_empty _ _) k)
    refine (relativeCohomology.map_map _ _ _ _ _ _ _ _ g1).trans
      (Eq.trans ?_ (relativeCohomology.map_map _ _ _ _ _ _ _ _ g2).symm)
    exact LinearMap.congr_fun (relativeCohomology.map_congr _ _ _ _ _ (ContinuousMap.ext fun p =>
      hF p.1 _)) u
  have h4 : 2 + k + 2 = 4 + k := by omega
  have := subsingleton_onePoint_compl_zero
  have h5 : steenrodSq 2 (κ '' IsBoxCollapse.core 0 k)ᶜ h4 u = 0 := by
    refine (h.bijective_map 0 (4 + k) hm).1 ((boxEquiv hV 4 k).symm.injective ?_)
    exact Subsingleton.elim _ _
  refine hφ ((boxEquiv isOpen_empty 4 k).injective ?_)
  rw [map_zero, ← steenrodSq_boxEquiv isOpen_empty rfl φ k h4, ← key, ← map_steenrodSq, h5,
    map_zero]

/-- **No null-homotopy.**  Let `κ` collapse the product of the Riemann sphere and a cube, and let
`c` collapse a compact space to the sphere of dimension three.  There is no homotopy from the
composite of `κ` and the Hopf map to the constant map that fixes the points over the base point. -/
theorem false_of_nullHomotopy {k : ℕ} {T Z : Type} [TopologicalSpace T] [T2Space T]
    [TopologicalSpace Z] [CompactSpace Z] {κ : C(OnePoint ℂ × (Fin k → I), T)} {pt : T}
    (h : IsBoxCollapse κ pt) {c : C(Z, OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ))}
    (hc : Surjective c) (hc' : ∀ z z', c z = c z' → z = z' ∨ c z = ∞)
    (G : C(I × (Z × (Fin k → I)), T))
    (h0 : ∀ z s, G (0, z, s) = κ (Complex.hopfMap (c z), s)) (h1 : ∀ z s, G (1, z, s) = pt)
    (hz : ∀ r z s, c z = ∞ → G (r, z, s) = pt)
    (hb : ∀ r z s i, s i = 0 ∨ s i = 1 → G (r, z, s) = pt) : False := by
  let Q : C(I × (Z × (Fin k → I)), ProjectivePlane × (Fin k → I)) :=
    ⟨fun p => (discPoint (p.1, c p.2.1), p.2.2), by fun_prop⟩
  have hs : Surjective Q := by
    rintro ⟨x, s⟩
    obtain ⟨⟨r, w⟩, rfl⟩ := surjective_discPoint x
    obtain ⟨z, rfl⟩ := hc w
    exact ⟨(r, z, s), rfl⟩
  have hQ : IsQuotientMap Q := Q.continuous.isClosedMap.isQuotientMap Q.continuous hs
  have hG : FactorsThrough G Q := by
    rintro ⟨r, z, s⟩ ⟨r', z', s'⟩ e
    obtain rfl : s = s' := congrArg Prod.snd e
    obtain ⟨h2, h3⟩ := eq_of_discPoint_eq (congrArg Prod.fst e)
    obtain rfl : r = r' := h2
    rcases h3 with h3 | h3 | ⟨h3, h4⟩
    · obtain rfl : r = 1 := h3
      rw [h1, h1]
    · rcases hc' z z' h3 with rfl | h4
      · rfl
      · rw [hz _ _ _ h4, hz _ _ _ (h3.symm.trans h4)]
    · obtain rfl : r = 0 := h3
      exact (h0 z s).trans ((congrArg (fun y => κ (y, s)) h4).trans (h0 z' s).symm)
  have hF (p) : hQ.lift G hG (Q p) = G p := DFunLike.congr_fun (hQ.lift_comp G hG) p
  refine false_of_extension h (hQ.lift G hG) (fun y s => ?_) fun p s i hi => ?_
  · obtain ⟨w, rfl⟩ := surjective_hopfMap y
    obtain ⟨z, rfl⟩ := hc w
    rw [← h0, ← hF, ← discPoint_zero]
    rfl
  · obtain ⟨⟨r, z, s'⟩, e⟩ := hs (p, s)
    obtain rfl : s' = s := congrArg Prod.snd e
    rw [← e, hF, hb r z s' i hi]

end ComplementaryLemmas.EtaEssential
