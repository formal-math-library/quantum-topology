/-
The rigid triangles of a split triple of families correspond.
-/
import Canon.FloerAnalysis.TriangleMap
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs
import Canon.Lemmas.FloerAnalysis.TRI.DomainLocallyConstant
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMapLevels
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Triangles of a split triple

Let three families on `S'` be the images of three families on `S` together with three curves `A`,
`B`, `G` in `W`, let every point off the two pieces lie in the region of a basepoint, and let the
structures over the triangle be split on the product piece.  If one holomorphic triangle `e₀` in
`W` has its edges on `A`, `B`, `G` and given vertices, then the rigid triangles of the old families
with `e₀` added are those of the new families, as soon as adding `e₀` keeps the index.  So the
triangle map of the new families is that of the old ones with the third vertex of `e₀` added
(Ozsváth and Szabó, holomorphic triangles and invariants for smooth four-manifolds, section 4.3).

## Main definitions

* `FloerAnalysis.Stab.glueMaps`: two maps of the disc with values in the two pieces, glued.
* `FloerAnalysis.Stab.IsSplitTriple`: the data.

## Main results

* `FloerAnalysis.Stab.IsSplitTriple.rigidTriangles_eq`: the triangles correspond.
* `FloerAnalysis.Stab.IsSplitTriple.triangleMap_comp`: the triangle maps, when the outer curves
  cross once.
* `FloerAnalysis.Stab.IsSplitTriple.lcomapDomain_triangleMap`: the entries at the third vertex.
-/

open Set Metric SymmetricProductSpace Filter HeegaardFloer

open scoped Manifold ContDiff Topology TensorProduct

noncomputable section

namespace FloerAnalysis.Stab

section Avoid

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} {a b c : Fin d → Set S} {x y v : SymmetricProductSpace S d}
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The structures over the open disc are the complex structure near the tuples that contain the
point `p`. -/
def IsFamilyStandardNear (J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (p : S) : Prop :=
  ∃ O : Set (SymmetricProductSpace S d), IsOpen O ∧
    (∀ s, p ∈ points s → s ∈ O) ∧
    ∀ z ∈ ball (0 : ℂ) 1, ∀ s ∈ O, ∀ v : Fin d → ℂ, J z s v = Complex.I • v

omit [RiemannSurface S] [Nonempty S] in
/-- A triangle that misses a point has multiplicity zero there. -/
theorem isTriangleMultiplicity_zero_of_notMem {p : S}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u)
    (hp : ∀ z, p ∉ points (u z)) :
    IsTriangleMultiplicity p
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus a) (torus b) (torus c) x y v) 0 := by
  refine ⟨u, hu, rfl, ∅, fun _ => 0, fun z hz => iff_of_false ?_ (Finset.notMem_empty z),
    by simp, by simp⟩
  rintro ⟨q, hq, i, rfl⟩
  refine hp ⟨z, hz⟩ ?_
  rw [← show diskExtension u z = u ⟨z, hz⟩ from dif_pos hz, ← hq]
  exact mem_points_mk.2 ⟨i, rfl⟩

/-- A holomorphic triangle of multiplicity zero at a basepoint misses the points of its region
near which the structures are standard. -/
theorem notMem_points_of_triangle {p w : S}
    (hp : p ∈ connectedComponentIn (⋃ j, a j ∪ b j ∪ c j)ᶜ w) (hstd : IsFamilyStandardNear J p)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hhol : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
        J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    (h0 : IsTriangleMultiplicity w
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus a) (torus b) (torus c) x y v) 0)
    (z : closedBall (0 : ℂ) 1) : p ∉ points (u z) := by
  have hw : w ∈ (⋃ j, a j ∪ b j ∪ c j)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨p, hp⟩
  have hoff : ∀ q ∈ connectedComponentIn (⋃ j, a j ∪ b j ∪ c j)ᶜ w,
      (∀ j, q ∉ a j) ∧ (∀ j, q ∉ b j) ∧ ∀ j, q ∉ c j := fun q hq => by
    have h := connectedComponentIn_subset _ _ hq
    simp only [mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] at h
    exact ⟨fun j => (h j).1.1, fun j => (h j).1.2, fun j => (h j).2⟩
  obtain ⟨hwa, hwb, hwc⟩ := hoff w (mem_connectedComponentIn hw)
  obtain ⟨H, hH, hHl, hHw⟩ :=
    ((isTriangleMultiplicity_mk_iff hwa hwb hwc hu).1 h0).of_isPreconnected
    SymmetricProductSpace.isQuotientMap_mk (fun _ _ => SymmetricProductSpace.mk_eq_mk_iff _ _)
    (MultiplicityUnique.continuousOn_diskExtension u) isPreconnected_connectedComponentIn
    (fun q hq => (triangle_boundary_off (hoff q hq).1 (hoff q hq).2.1 (hoff q hq).2.2 hu).2)
    (mem_connectedComponentIn hw) hp
  obtain ⟨O, hO, hpO, hJ⟩ := hstd
  intro hmem
  obtain ⟨P, hP⟩ := SymmetricProductSpace.mk_surjective (u z)
  obtain ⟨i, hi⟩ := mem_points_mk.1 (hP.symm ▸ hmem)
  refine (Polygon.nonneg_of_hasWinding (J := J) hO ?_ hJ hsm (fun ζ hζ _ => hhol ζ hζ) ?_
    hH hHl hHw).2 rfl z ⟨P, ⟨i, hi⟩, hP⟩
  · rintro _ ⟨q, ⟨j, hj⟩, rfl⟩
    exact hpO _ (mem_points_mk.2 ⟨j, hj⟩)
  · rintro ζ hζ ⟨q, ⟨j, hj⟩, hq⟩
    exact (triangle_boundary_off (hoff p hp).1 (hoff p hp).2.1 (hoff p hp).2.2 hu).1 ζ hζ
      (hq ▸ mem_points_mk.2 ⟨j, hj⟩)

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point off the curves lies in its own region. -/
theorem mem_connectedComponentIn_self {t : S} (ht : ∀ j, t ∉ a j ∧ t ∉ b j ∧ t ∉ c j) :
    t ∈ connectedComponentIn (⋃ j, a j ∪ b j ∪ c j)ᶜ t :=
  mem_connectedComponentIn (by simpa [mem_iUnion, and_assoc] using ht)

omit [Nonempty S] in
/-- A complex differentiable map of an open plane set into a surface is smooth over the reals and
its derivative commutes with `i`. -/
theorem smooth_and_mfderiv_I_of_mdifferentiableAt {f : ℂ → S} {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ z ∈ U, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) {z : ℂ} (hz : z ∈ U) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z ∧
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z Complex.I : ℂ) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (1 : ℂ)) := by
  set φ := chartAt ℂ (f z)
  have hN : IsOpen (U ∩ f ⁻¹' φ.source) := ContinuousOn.isOpen_inter_preimage
    (fun w hw => (hf w hw).continuousAt.continuousWithinAt) hU φ.open_source
  have hzN : z ∈ U ∩ f ⁻¹' φ.source := ⟨hz, mem_chart_source ℂ (f z)⟩
  have hd : DifferentiableOn ℂ (φ ∘ f) (U ∩ f ⁻¹' φ.source) := fun w hw =>
    (mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hw.2).comp w
        (hf w hw.1))).differentiableWithinAt
  have ha := hd.analyticAt (hN.mem_nhds hzN)
  have hsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z := by
    rw [contMDiffAt_iff_target]
    refine ⟨(hf z hz).continuousAt, contMDiffAt_iff_contDiffAt.2 ?_⟩
    simpa [extChartAt, Function.comp_def, φ] using (ha.contDiffAt (n := ∞)).restrict_scalars ℝ
  refine ⟨hsm, ?_⟩
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z with hL
  have h1 : HasFDerivAt (fun w => chartAt ℂ (f z) (f w)) L z :=
    HeegaardFloer.StandardDisk.hasFDerivAt_chartAt_comp (hsm.mdifferentiableAt (by simp)) hL
  have h2 := h1.unique (ha.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  show L Complex.I = Complex.I * L 1
  simp [h2]

end Avoid

section Glue

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] {d : ℕ}
  {e : OpenPartialHomeomorph S S'} {W : Set S'} {e₂ : C(closedBall (0 : ℂ) 1, S')}

/-- A map into the old symmetric product and a map into the surface, glued; it is a constant of no
significance when the first leaves the domain of `e`. -/
def glueMaps (e : OpenPartialHomeomorph S S') (e₂ : C(closedBall (0 : ℂ) 1, S'))
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1)) :=
  open Classical in
  if h : ∀ z, ∀ x ∈ points (u z), x ∈ e.source then
    ⟨fun z => gluePoint e (u z, e₂ z), by
      have hm : Continuous fun z => mapPoints d e (u z) :=
        (mapPoints d e).continuousOn.comp_continuous u.continuous h
      exact continuous_appendPoint.comp (hm.prodMk e₂.continuous)⟩
  else ContinuousMap.const _ (gluePoint e (u ⟨0, mem_closedBall_self zero_le_one⟩,
    e₂ ⟨0, mem_closedBall_self zero_le_one⟩))

/-- The values of the glued map. -/
theorem glueMaps_apply {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z, ∀ x ∈ points (u z), x ∈ e.source) (z : closedBall (0 : ℂ) 1) :
    glueMaps e e₂ u z = gluePoint e (u z, e₂ z) := by
  rw [glueMaps, dif_pos hu]
  rfl

/-- Gluing a fixed map is injective on the maps into the domain of `e`. -/
theorem glueMaps_injective (h : Disjoint e.target W) (he₂ : ∀ z, e₂ z ∈ W)
    {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z, ∀ x ∈ points (u z), x ∈ e.source) (hv : ∀ z, ∀ x ∈ points (v z), x ∈ e.source)
    (he : glueMaps e e₂ u = glueMaps e e₂ v) : u = v := by
  ext1 z
  have h' := ContinuousMap.congr_fun he z
  rw [glueMaps_apply hu, glueMaps_apply hv] at h'
  exact congrArg Prod.fst (injOn_gluePoint h ⟨hu z, he₂ z⟩ ⟨hv z, he₂ z⟩ h')

/-- A map of the disc into the product piece with one point in `W` somewhere is glued. -/
theorem exists_glueMaps_eq (h : Disjoint e.target W) (hW : IsOpen W)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))}
    (hmem : ∀ z, ∀ r ∈ points (u z), r ∈ e.target ∪ W) {z₀ : closedBall (0 : ℂ) 1}
    {x : SymmetricProductSpace S d} {p : S'} (hxp : (x, p) ∈ piece d e W)
    (h₀ : u z₀ = gluePoint e (x, p)) :
    ∃ (u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (f : C(closedBall (0 : ℂ) 1, S')),
      (∀ z, (u₁ z, f z) ∈ piece d e W) ∧ glueMaps e f u₁ = u := by
  classical
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hcount : (points (u z₀)).countP (· ∈ W) = 1 := by
    have hno : ∀ r ∈ (points x).map e, r ∉ W := fun r hr => by
      obtain ⟨r', hr', rfl⟩ := Multiset.mem_map.1 hr
      exact disjoint_left.1 h (e.map_source (hxp.1 r' hr'))
    rw [h₀, points_gluePoint, Multiset.countP_cons_of_pos _ hxp.2,
      Multiset.countP_eq_zero.2 hno]
  obtain ⟨v, f, hsplit⟩ := exists_split e.open_target hW h u hmem hcount
  have hv : ∀ z, v z ∈ (mapPoints d e).target := fun z => (hsplit z).2.1
  refine ⟨⟨fun z => (mapPoints d e).symm (v z),
    (mapPoints d e).continuousOn_symm.comp_continuous v.continuous hv⟩, f,
    fun z => ⟨(mapPoints d e).map_target (hv z), (hsplit z).2.2⟩, ContinuousMap.ext fun z => ?_⟩
  have hs : ∀ z, ∀ x ∈ points ((mapPoints d e).symm (v z)), x ∈ e.source := fun z =>
    (mapPoints d e).map_target (hv z)
  rw [glueMaps_apply hs, (hsplit z).1]
  exact congrArg (fun t => appendPoint (t, f z)) ((mapPoints d e).right_inv (hv z))

end Glue

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d k : ℕ}

/-- The data of a triple of families on `S` with structures `J` and of a triple on `S'` with
structures `J'` that is split along the image of `e` and the open set `W` with the curves `A`,
`B`, `G`: one holomorphic triangle `e₀` in `W` between these curves has the vertices `p`, `q`,
`r`, and along it the structures of the old factor are `J`. -/
structure IsSplitTriple (e : OpenPartialHomeomorph S S') (W A B G : Set S') (p q r : S')
    (e₀ : C(closedBall (0 : ℂ) 1, S'))
    (a b c : Fin d → Set S) (w : Fin k → S)
    (J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (a' b' c' : Fin (d + 1) → Set S') (w' : Fin k → S')
    (J' : ℂ → ∀ x : SymmetricProductSpace S' (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target
  disjoint : Disjoint e.target W
  isOpen : IsOpen W
  lower_new : A ⊆ W
  middle_new : B ⊆ W
  upper_new : G ⊆ W
  triangle : IsWhitneyTriangle A B G p q r e₀
  triangle_mem : ∀ z, e₀ z ∈ W
  triangle_smooth : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e₀) z
  triangle_unique : ∀ f : C(closedBall (0 : ℂ) 1, S'), (∀ z, f z ∈ W) →
    IsWhitneyTriangle A B G p q r f →
    (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension f) z) → f = e₀
  lower_source : ∀ i, a i ⊆ e.source
  middle_source : ∀ i, b i ⊆ e.source
  upper_source : ∀ i, c i ⊆ e.source
  torus_lower : torus a' = torus (Fin.cons A fun i => e '' a i)
  torus_middle : torus b' = torus (Fin.cons B fun i => e '' b i)
  torus_upper : torus c' = torus (Fin.cons G fun i => e '' c i)
  w_off : ∀ i j, w i ∉ a j ∧ w i ∉ b j ∧ w i ∉ c j
  w_off' : ∀ i j, w' i ∉ a' j ∧ w' i ∉ b' j ∧ w' i ∉ c' j
  w_source : ∀ i, w i ∈ e.source
  w_eq : ∀ i, w' i = e (w i)
  standard_w : ∀ i, IsFamilyStandardNear J (w i)
  standard_w' : ∀ i, IsFamilyStandardNear J' (w' i)
  exists_split : ∃ K : ℂ → S' → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
    (∀ z ∈ ball (0 : ℂ) 1, IsSplit e W (fun _ => K z) fun _ => J' z) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∀ x : SymmetricProductSpace S d,
        (∀ p ∈ points x, p ∈ e.source) → K z (diskExtension e₀ z) x = J z x
  neck : ∀ p, p ∉ e.source →
    (∃ i, p ∈ connectedComponentIn (⋃ j, a j ∪ b j ∪ c j)ᶜ (w i)) ∧ IsFamilyStandardNear J p
  neck' : ∀ p, p ∉ e.target ∪ W →
    (∃ i, p ∈ connectedComponentIn (⋃ j, a' j ∪ b' j ∪ c' j)ᶜ (w' i)) ∧
      IsFamilyStandardNear J' p

namespace IsSplitTriple

variable {e : OpenPartialHomeomorph S S'} {W A B G : Set S'} {p q r : S'}
  {e₀ : C(closedBall (0 : ℂ) 1, S')} {a b c : Fin d → Set S} {w : Fin k → S}
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {a' b' c' : Fin (d + 1) → Set S'} {w' : Fin k → S'}
  {J' : ℂ → ∀ x : SymmetricProductSpace S' (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x}
  (h : IsSplitTriple e W A B G p q r e₀ a b c w J a' b' c' w' J')
  {x y v : SymmetricProductSpace S d}

include h

/-- The vertices of the triangle of the summand lie on its curves. -/
theorem mem_vertices : (p ∈ A ∧ p ∈ B) ∧ (q ∈ B ∧ q ∈ G) ∧ (r ∈ A ∧ r ∈ G) := by
  obtain ⟨hp, hq, hr, hA, hB, hG⟩ := h.triangle
  let zm : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  let z₁ : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  let zp : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  refine ⟨⟨hp zm rfl ▸ hA zm ?_ ?_, hp zm rfl ▸ hB zm ?_ ?_ ?_⟩,
    ⟨hq z₁ rfl ▸ hB z₁ ?_ ?_ ?_, hq z₁ rfl ▸ hG z₁ ?_ ?_ ?_⟩,
    ⟨hr zp rfl ▸ hA zp ?_ ?_, hr zp rfl ▸ hG zp ?_ ?_ ?_⟩⟩ <;> simp [zm, z₁, zp]

/-- An old triangle with the triangle of the summand added is a triangle of the new tori. -/
theorem isWhitneyTriangle {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hs : ∀ z, ∀ p ∈ points (u z), p ∈ e.source)
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u) :
    IsWhitneyTriangle (torus a') (torus b') (torus c') (gluePoint e (x, p))
      (gluePoint e (y, q)) (gluePoint e (v, r)) (glueMaps e e₀ u) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := h.triangle
  simp only [IsWhitneyTriangle, glueMaps_apply hs, h.torus_lower, h.torus_middle, h.torus_upper,
    torus_cons]
  exact ⟨fun z hz => by rw [h1 z hz, t1 z hz], fun z hz => by rw [h2 z hz, t2 z hz],
    fun z hz => by rw [h3 z hz, t3 z hz],
    fun z hz hre => mem_image_of_mem _ ⟨h4 z hz hre, t4 z hz hre⟩,
    fun z hz hre him => mem_image_of_mem _ ⟨h5 z hz hre him, t5 z hz hre him⟩,
    fun z hz hre him => mem_image_of_mem _ ⟨h6 z hz hre him, t6 z hz hre him⟩⟩

/-- The class of the glued triangle avoids the basepoints exactly when that of the old one does. -/
theorem isWFree_iff {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hs : ∀ z, ∀ p ∈ points (u z), p ∈ e.source)
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hhol : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
        J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    (hu' : IsWhitneyTriangle (torus a') (torus b') (torus c') (gluePoint e (x, p))
      (gluePoint e (y, q)) (gluePoint e (v, r)) (glueMaps e e₀ u))
    (hsm' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (diskExtension (glueMaps e e₀ u))
      (ball 0 1))
    (hhol' : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (diskExtension (glueMaps e e₀ u)) z Complex.I =
        J' z (diskExtension (glueMaps e e₀ u) z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (diskExtension (glueMaps e e₀ u)) z
            (1 : ℂ))) :
    IsWFreeTriangle w' (Quot.mk _ ⟨_, hu'⟩ : TriangleClass (torus a') (torus b') (torus c')
        (gluePoint e (x, p)) (gluePoint e (y, q)) (gluePoint e (v, r))) ↔
      IsWFreeTriangle w (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus a) (torus b) (torus c)
        x y v) := by
  have key : ∀ i z, w' i ∈ points (glueMaps e e₀ u z) ↔ w i ∈ points (u z) := fun i z => by
    rw [h.w_eq, glueMaps_apply hs]
    exact mem_points_gluePoint_iff (q := (u z, e₀ z)) h.disjoint ⟨hs z, h.triangle_mem z⟩
      (h.w_source i)
  constructor
  · intro hn i n
    have hz := isTriangleMultiplicity_zero_of_notMem hu fun z hz =>
      notMem_points_of_triangle (mem_connectedComponentIn_self (h.w_off' i)) (h.standard_w' i)
        hu' hsm' hhol'
        ((hn i 0).2 rfl) z ((key i z).2 hz)
    exact ⟨fun hm => isTriangleMultiplicity_unique (h.w_off i) hm hz, fun he => he ▸ hz⟩
  · intro hn i n
    have hz := isTriangleMultiplicity_zero_of_notMem hu' fun z hz =>
      notMem_points_of_triangle (mem_connectedComponentIn_self (h.w_off i)) (h.standard_w i)
        hu hsm hhol
        ((hn i 0).2 rfl) z ((key i z).1 hz)
    exact ⟨fun hm => isTriangleMultiplicity_unique (h.w_off' i) hm hz, fun he => he ▸ hz⟩

/-- The old triangle with the triangle of the summand added solves the split equation. -/
theorem isHolomorphic_glueMaps {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hs : ∀ z, ∀ p ∈ points (u z), p ∈ e.source)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hhol : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
        J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ))) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (diskExtension (glueMaps e e₀ u)) (ball 0 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (diskExtension (glueMaps e e₀ u)) z Complex.I =
          J' z (diskExtension (glueMaps e e₀ u) z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (diskExtension (glueMaps e e₀ u)) z
              (1 : ℂ)) := by
  obtain ⟨K, hK, hKJ⟩ := h.exists_split
  set f : ℂ → SymmetricProductSpace S d × S' :=
    fun z => (diskExtension u z, diskExtension e₀ z)
  have hmem : ∀ z, f z ∈ piece d e W := fun z => by
    simp only [f, diskExtension]
    split_ifs <;> exact ⟨hs _, h.triangle_mem _⟩
  have hext : diskExtension (glueMaps e e₀ u) = fun z => gluePoint e (f z) := by
    funext z
    simp only [f, diskExtension]
    split_ifs <;> exact glueMaps_apply hs _
  have hnew : ∀ z ∈ ball (0 : ℂ) 1,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (diskExtension e₀) z ∧
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension e₀) z Complex.I : ℂ) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension e₀) z (1 : ℂ)) :=
    fun z hz => smooth_and_mfderiv_I_of_mdifferentiableAt isOpen_ball h.triangle_smooth hz
  have hf : ∀ z ∈ ball (0 : ℂ) 1,
      ContMDiffAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ f z := fun z hz =>
    (hsm.contMDiffAt (isOpen_ball.mem_nhds hz)).prodMk (hnew z hz).1
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [hext]
    exact ((contMDiffAt_gluePoint h.contMDiffOn h.contMDiffOn_symm (hmem z)).comp z
      (hf z hz)).contMDiffWithinAt
  · have hmd := (hf z hz).mdifferentiableAt (by simp)
    rw [hext, mfderiv_gluePoint_comp h.contMDiffOn h.contMDiffOn_symm hmd (hmem z),
      mfderiv_gluePoint_comp h.contMDiffOn h.contMDiffOn_symm hmd (hmem z)]
    refine Eq.trans ?_ (hK z hz 0 ⟨le_rfl, zero_le_one⟩ _ (hmem z) _ _).symm
    congr 1
    refine Prod.ext ?_ (hnew z hz).2
    rw [hhol z hz, ← hKJ z hz _ (diskExtension_mem_source hs z)]

/-- A holomorphic triangle of the new tori in a class that avoids the basepoints is an old one
with the triangle of the summand added. -/
theorem exists_eq_glueMaps (hx : x ∈ torus a)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))}
    (hu : IsWhitneyTriangle (torus a') (torus b') (torus c') (gluePoint e (x, p))
      (gluePoint e (y, q)) (gluePoint e (v, r)) u)
    (hy : y ∈ torus b) (hv : v ∈ torus a)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hhol : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (diskExtension u) z Complex.I =
        J' z (diskExtension u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (diskExtension u) z (1 : ℂ)))
    (hfree : IsWFreeTriangle w' (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus a') (torus b')
      (torus c') (gluePoint e (x, p)) (gluePoint e (y, q)) (gluePoint e (v, r)))) :
    ∃ u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      (∀ z, ∀ p ∈ points (u₁ z), p ∈ e.source) ∧
      IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u₁ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u₁) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u₁) z Complex.I =
          J z (diskExtension u₁ z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u₁) z (1 : ℂ))) ∧
      glueMaps e e₀ u₁ = u := by
  obtain ⟨⟨hpA, -⟩, ⟨hqB, -⟩, hrA, -⟩ := h.mem_vertices
  obtain ⟨K, hK, hKJ⟩ := h.exists_split
  have hmem : ∀ z, ∀ s ∈ points (u z), s ∈ e.target ∪ W := fun z s hs => by
    by_contra hcon
    obtain ⟨⟨i, hi⟩, hstd⟩ := h.neck' s hcon
    exact notMem_points_of_triangle hi hstd hu hsm hhol ((hfree i 0).2 rfl) z hs
  have hxp : (x, p) ∈ piece d e W := mem_piece_of_mem_torus h.lower_source hx (h.lower_new hpA)
  obtain ⟨u₁, f, hpc, heq⟩ := exists_glueMaps_eq h.disjoint h.isOpen hmem hxp
    (hu.1 ⟨-Complex.I, by simp⟩ rfl)
  have hs : ∀ z, ∀ p ∈ points (u₁ z), p ∈ e.source := fun z => (hpc z).1
  have hval : ∀ z, u z = gluePoint e (u₁ z, f z) := fun z => by
    rw [← heq, glueMaps_apply hs]
  have hbd : ∀ {α : Fin d → Set S} {D : Set S'}, (∀ i, α i ⊆ e.source) → D ⊆ W → ∀ z,
      u z ∈ torus (Fin.cons D fun i => e '' α i) → u₁ z ∈ torus α ∧ f z ∈ D := by
    intro α D hα hD z hz
    rw [torus_cons, hval] at hz
    obtain ⟨⟨t, s⟩, ⟨ht, hsD⟩, hts⟩ := hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injOn_gluePoint h.disjoint
      (mem_piece_of_mem_torus hα ht (hD hsD)) (hpc z) hts
    exact ⟨ht, hsD⟩
  have hcor : ∀ {t : SymmetricProductSpace S d} {s : S'}, (t, s) ∈ piece d e W → ∀ z,
      u z = gluePoint e (t, s) → u₁ z = t ∧ f z = s := fun ht z hz =>
    Prod.mk.injEq .. ▸ injOn_gluePoint h.disjoint (hpc z) ht ((hval z).symm.trans hz)
  have hyq : (y, q) ∈ piece d e W := mem_piece_of_mem_torus h.middle_source hy (h.middle_new hqB)
  have hvr : (v, r) ∈ piece d e W := mem_piece_of_mem_torus h.lower_source hv (h.lower_new hrA)
  have hA := fun z hz hre => hbd h.lower_source h.lower_new z
    (h.torus_lower ▸ hu.2.2.2.1 z hz hre)
  have hB := fun z hz hre him => hbd h.middle_source h.middle_new z
    (h.torus_middle ▸ hu.2.2.2.2.1 z hz hre him)
  have hG := fun z hz hre him => hbd h.upper_source h.upper_new z
    (h.torus_upper ▸ hu.2.2.2.2.2 z hz hre him)
  set F : ℂ → SymmetricProductSpace S d × S' :=
    fun z => (diskExtension u₁ z, diskExtension f z) with hF
  have hFmem : ∀ z, F z ∈ piece d e W := fun z => by
    simp only [hF, diskExtension]
    split_ifs <;> exact hpc _
  have hFu : diskExtension u = fun z => gluePoint e (F z) := by
    funext z
    simp only [hF, diskExtension]
    split_ifs <;> exact hval _
  have hFc : ∀ z ∈ ball (0 : ℂ) 1, ContinuousAt F z := fun z hz =>
    ((MultiplicityUnique.continuousOn_diskExtension u₁).prodMk
      (MultiplicityUnique.continuousOn_diskExtension f)).continuousAt
        (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hsmF : ∀ z ∈ ball (0 : ℂ) 1,
      ContMDiffAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ F z := fun z hz =>
    contMDiffAt_of_gluePoint_comp h.contMDiffOn h.contMDiffOn_symm h.disjoint (hFc z hz)
      (hFmem z) (hFu ▸ hsm.contMDiffAt (isOpen_ball.mem_nhds hz))
  have heqs : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u₁) z Complex.I =
          K z (diskExtension f z) (diskExtension u₁ z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u₁) z (1 : ℂ)) ∧
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension f) z Complex.I : ℂ) =
          Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension f) z (1 : ℂ)) := by
    intro z hz
    have hmd := (hsmF z hz).mdifferentiableAt (by simp)
    have hz' := hhol z hz
    rw [hFu, mfderiv_gluePoint_comp h.contMDiffOn h.contMDiffOn_symm hmd (hFmem z),
      mfderiv_gluePoint_comp h.contMDiffOn h.contMDiffOn_symm hmd (hFmem z)] at hz'
    exact Prod.mk.injEq .. ▸ (bijective_mfderiv_gluePoint h.contMDiffOn h.contMDiffOn_symm
      h.disjoint (hFmem z)).1 (hz'.trans (hK z hz 0 ⟨le_rfl, zero_le_one⟩ _ (hFmem z) _ _))
  obtain rfl : f = e₀ := h.triangle_unique f (fun z => (hpc z).2)
    ⟨fun z hz => (hcor hxp z (hu.1 z hz)).2, fun z hz => (hcor hyq z (hu.2.1 z hz)).2,
      fun z hz => (hcor hvr z (hu.2.2.1 z hz)).2, fun z hz hre => (hA z hz hre).2,
      fun z hz hre him => (hB z hz hre him).2, fun z hz hre him => (hG z hz hre him).2⟩
    fun z hz => mdifferentiableAt_complex_of_real ((hsmF z hz).snd.mdifferentiableAt (by simp))
      (heqs z hz).2
  exact ⟨u₁, hs,
    ⟨fun z hz => (hcor hxp z (hu.1 z hz)).1, fun z hz => (hcor hyq z (hu.2.1 z hz)).1,
      fun z hz => (hcor hvr z (hu.2.2.1 z hz)).1, fun z hz hre => (hA z hz hre).1,
      fun z hz hre him => (hB z hz hre him).1, fun z hz hre him => (hG z hz hre him).1⟩,
    fun z hz => (hsmF z hz).fst.contMDiffWithinAt, fun z hz => by
      rw [(heqs z hz).1, hKJ z hz _ (diskExtension_mem_source hs z)], heq⟩

/-- The values of a holomorphic triangle of the old families that avoids the basepoints lie in the
domain of `e`. -/
theorem forall_mem_source {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) (ball 0 1))
    (hhol : ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z Complex.I =
        J z (diskExtension u z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z (1 : ℂ)))
    (hfree : IsWFreeTriangle w (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus a) (torus b) (torus c)
      x y v)) :
    ∀ z, ∀ p ∈ points (u z), p ∈ e.source := fun z s hs => by
  by_contra hcon
  obtain ⟨⟨i, hi⟩, hstd⟩ := h.neck s hcon
  exact notMem_points_of_triangle hi hstd hu hsm hhol ((hfree i 0).2 rfl) z hs

omit h in
/-- Adding the triangle of the summand keeps the index of every class of the old families. -/
def KeepsIndex (e : OpenPartialHomeomorph S S') (e₀ : C(closedBall (0 : ℂ) 1, S')) (p q r : S')
    (a b c : Fin d → Set S) (a' b' c' : Fin (d + 1) → Set S') : Prop :=
  ∀ (x y v : SymmetricProductSpace S d)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (hu : IsWhitneyTriangle (torus a) (torus b) (torus c) x y v u)
    (hu' : IsWhitneyTriangle (torus a') (torus b') (torus c') (gluePoint e (x, p))
      (gluePoint e (y, q)) (gluePoint e (v, r)) (glueMaps e e₀ u)),
    (∀ z, ∀ p ∈ points (u z), p ∈ e.source) → ∀ μ,
      IsTriangleIndex a' b' c' (Quot.mk _ ⟨_, hu'⟩ : TriangleClass (torus a') (torus b')
          (torus c') (gluePoint e (x, p)) (gluePoint e (y, q)) (gluePoint e (v, r))) μ ↔
        IsTriangleIndex a b c
          (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus a) (torus b) (torus c) x y v) μ

variable (hindex : KeepsIndex e e₀ p q r a b c a' b' c')

include hindex

/-- **The rigid triangles correspond**: adding the triangle of the summand is a bijection of the
rigid triangles of the old families onto those of the new ones. -/
theorem rigidTriangles_eq (hx : x ∈ torus a) (hy : y ∈ torus b) (hv : v ∈ torus a) :
    InjOn (glueMaps e e₀) (rigidTriangles a b c w J x y v) ∧
      rigidTriangles a' b' c' w' J' (gluePoint e (x, p)) (gluePoint e (y, q))
          (gluePoint e (v, r)) = glueMaps e e₀ '' rigidTriangles a b c w J x y v := by
  have hsrc : ∀ u ∈ rigidTriangles a b c w J x y v,
      ∀ z, ∀ p ∈ points (u z), p ∈ e.source := by
    rintro u ⟨ψ, hfree, -, hu, rfl, hsm, hhol⟩
    exact h.forall_mem_source hu hsm hhol hfree
  refine ⟨fun u hu u' hu' he =>
    glueMaps_injective h.disjoint h.triangle_mem (hsrc u hu) (hsrc u' hu') he, ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro u' ⟨ψ, hfree, hμ, hu', rfl, hsm', hhol'⟩
    obtain ⟨u, hs, hu, hsm, hhol, rfl⟩ := h.exists_eq_glueMaps hx hu' hy hv hsm' hhol' hfree
    exact ⟨u, ⟨_, (h.isWFree_iff hs hu hsm hhol hu' hsm' hhol').1 hfree,
      fun μ => (hindex x y v u hu hu' hs μ).symm.trans (hμ μ), hu, rfl, hsm, hhol⟩, rfl⟩
  · rintro _ ⟨u, hu₀, rfl⟩
    have hs := hsrc u hu₀
    obtain ⟨ψ, hfree, hμ, hu, rfl, hsm, hhol⟩ := hu₀
    obtain ⟨hsm', hhol'⟩ := h.isHolomorphic_glueMaps hs hsm hhol
    have hu' := h.isWhitneyTriangle hs hu
    exact ⟨_, (h.isWFree_iff hs hu hsm hhol hu' hsm' hhol').2 hfree,
      fun μ => (hindex x y v u hu hu' hs μ).trans (hμ μ), hu', rfl, hsm', hhol'⟩

omit hindex in
/-- Old common points with crossings of the summand added are common points of the new tori. -/
theorem gluePoint_mem_inter :
    (∀ x ∈ torus a ∩ torus b, gluePoint e (x, p) ∈ torus a' ∩ torus b') ∧
      (∀ y ∈ torus b ∩ torus c, gluePoint e (y, q) ∈ torus b' ∩ torus c') ∧
      ∀ v ∈ torus a ∩ torus c, gluePoint e (v, r) ∈ torus a' ∩ torus c' := by
  obtain ⟨⟨hpA, hpB⟩, ⟨hqB, hqG⟩, hrA, hrG⟩ := h.mem_vertices
  simp only [h.torus_lower, h.torus_middle, h.torus_upper, torus_cons]
  exact ⟨fun x hx => ⟨mem_image_of_mem _ ⟨hx.1, hpA⟩, mem_image_of_mem _ ⟨hx.2, hpB⟩⟩,
    fun x hx => ⟨mem_image_of_mem _ ⟨hx.1, hqB⟩, mem_image_of_mem _ ⟨hx.2, hqG⟩⟩,
    fun x hx => ⟨mem_image_of_mem _ ⟨hx.1, hrA⟩, mem_image_of_mem _ ⟨hx.2, hrG⟩⟩⟩

omit hindex in
/-- Adding the third vertex is injective. -/
theorem injective_addThird :
    Function.Injective fun v : ↥(torus a ∩ torus c) =>
      (⟨gluePoint e (v.1, r), h.gluePoint_mem_inter.2.2 v v.2⟩ : ↥(torus a' ∩ torus c')) := by
  obtain ⟨-, -, hrA, -⟩ := h.mem_vertices
  exact fun v v' hv => Subtype.ext (congrArg Prod.fst (injOn_gluePoint h.disjoint
    (mem_piece_of_mem_torus h.lower_source v.2.1 (h.lower_new hrA))
    (mem_piece_of_mem_torus h.lower_source v'.2.1 (h.lower_new hrA))
    (congrArg Subtype.val hv)))

omit hindex in
/-- Adding the third vertex is a bijection of the generators of the outer pairs when the outer
curves of the summand cross only there. -/
theorem bijective_addThird (hAG : A ∩ G = {r}) :
    Function.Bijective fun v : ↥(torus a ∩ torus c) =>
      (⟨gluePoint e (v.1, r), h.gluePoint_mem_inter.2.2 v v.2⟩ : ↥(torus a' ∩ torus c')) := by
  refine ⟨h.injective_addThird, fun v' => ?_⟩
  have hv : v'.1 ∈ torus (Fin.cons A fun i => e '' a i) ∩
      torus (Fin.cons G fun i => e '' c i) := by
    rw [← h.torus_lower, ← h.torus_upper]; exact v'.2
  rw [torus_cons_inter h.disjoint h.lower_source h.upper_source h.lower_new h.upper_new hAG] at hv
  obtain ⟨v, hv, he⟩ := hv
  exact ⟨⟨v, hv⟩, Subtype.ext he⟩

/-- **The entries at the third vertex**: with finitely many outputs the coefficients of the new map
there, at generators with the first two vertices added, are those of the old one. -/
theorem lcomapDomain_triangleMap [Finite ↥(torus a ∩ torus c)] [Finite ↥(torus a' ∩ torus c')] :
    Finsupp.lcomapDomain (R := ZMod 2) _ h.injective_addThird ∘ₗ triangleMap a' b' c' w' J' ∘ₗ
        TensorProduct.map
          (Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun x : ↥(torus a ∩ torus b) =>
            (⟨gluePoint e (x.1, p), h.gluePoint_mem_inter.1 x x.2⟩ : ↥(torus a' ∩ torus b')))
          (Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun y : ↥(torus b ∩ torus c) =>
            (⟨gluePoint e (y.1, q), h.gluePoint_mem_inter.2.1 y y.2⟩ : ↥(torus b' ∩ torus c'))) =
      triangleMap a b c w J := by
  refine TensorProduct.ext ?_
  ext x y v
  obtain ⟨hinjOn, heq⟩ := h.rigidTriangles_eq hindex x.2.1 y.2.1 v.2.1
  simp [triangleMap_single_tmul_single_apply, heq, hinjOn.ncard_image]

/-- **The triangle maps**: when the outer curves of the summand cross once, at generators with the
first two vertices of the summand added the new map is the old one with the third vertex added. -/
theorem triangleMap_comp (hAG : A ∩ G = {r}) :
    triangleMap a' b' c' w' J' ∘ₗ
        TensorProduct.map
          (Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun x : ↥(torus a ∩ torus b) =>
            (⟨gluePoint e (x.1, p), h.gluePoint_mem_inter.1 x x.2⟩ : ↥(torus a' ∩ torus b')))
          (Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun y : ↥(torus b ∩ torus c) =>
            (⟨gluePoint e (y.1, q), h.gluePoint_mem_inter.2.1 y y.2⟩ : ↥(torus b' ∩ torus c'))) =
      (Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun v : ↥(torus a ∩ torus c) =>
          (⟨gluePoint e (v.1, r), h.gluePoint_mem_inter.2.2 v v.2⟩ : ↥(torus a' ∩ torus c'))) ∘ₗ
        triangleMap a b c w J := by
  refine TensorProduct.ext' fun f g => ?_
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => rw [TensorProduct.add_tmul, map_add, map_add, hf, hf']
  | single x m =>
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add g g' hg hg' => rw [TensorProduct.tmul_add, map_add, map_add, hg, hg']
  | single y n =>
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, triangleMap, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_single_tmul_single, Finsupp.linearCombination_single]
  rw [Finsupp.mapDomain_smul]
  congr 1
  have hinj := h.injective_addThird
  refine Eq.trans ?_ (AddMonoidHom.map_finsum_of_injective (Finsupp.mapDomain.addMonoidHom
    fun v : ↥(torus a ∩ torus c) =>
      (⟨gluePoint e (v.1, r), h.gluePoint_mem_inter.2.2 v v.2⟩ : ↥(torus a' ∩ torus c')))
    (Finsupp.mapDomain_injective hinj) _).symm
  rw [← finsum_comp_equiv (Equiv.ofBijective _ (h.bijective_addThird hAG))]
  refine finsum_congr fun v => ?_
  simp only [Equiv.ofBijective_apply, Finsupp.mapDomain.addMonoidHom_apply,
    Finsupp.mapDomain_single]
  obtain ⟨hinjOn, heq⟩ := h.rigidTriangles_eq hindex x.2.1 y.2.1 v.2.1
  rw [heq, hinjOn.ncard_image]

end IsSplitTriple

end FloerAnalysis.Stab

end
