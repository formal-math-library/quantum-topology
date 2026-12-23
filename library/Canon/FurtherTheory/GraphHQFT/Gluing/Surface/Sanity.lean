import Canon.FurtherTheory.GraphHQFT.Gluing.Surface
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Dipole
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.UnionUnique
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Winding

/-!
# Tests for coloured `G`-surfaces

* The tracks of a marked point are the homotopy classes of paths to the point that is pushed a
  little in the tangent direction.  Loops act simply transitively on them.  A straight path into a
  marked point is such a path if it comes from the tangent direction, and only then.
* A track has exactly one element `μ`, which winds once around the marked point, and those of two
  tracks are conjugate.
* Example: a torus with two marked points, whose elements `μ` come from any loop in the target.  It
  can be coloured by any objects of these degrees.
* An isomorphism carries the element `μ` of a track to that of its image.  The identity of a surface
  is one only between equal marked surfaces.
* The colours along one track of every marked point can be chosen at will in their degrees, and in no
  others.
* The isomorphisms of coloured surfaces over an isomorphism of marked surfaces are the families of
  isomorphisms of the colours along one track of every marked point.  For `U = univ` they are an
  equivalence relation.
* Two coloured surfaces have a disjoint union, with the marked points of both, and only one.
-/

namespace FurtherTheory.GraphHQFT.SurfaceSanity

open Set Topology CategoryTheory TensorCat HQFT MarkedSurface
open scoped Manifold Real

universe w w' v' v u

variable {X : Type v'} [TopologicalSpace X] {x : X} {M N : MarkedSurface X x} {p q : M.Point}
  {a : M.marks}

/-- Every marked point has a track, and all of them begin in the same base point. -/
theorem existsUnique_point (a : M.marks) : ∃! p : M.Point, Nonempty (M.Track p a) := by
  obtain ⟨p, ⟨γ⟩⟩ := M.exists_track a
  exact ⟨p, ⟨γ⟩, fun q ⟨δ⟩ => δ.point_eq γ⟩

/-- **Comparison.**  The tracks of a marked point are the homotopy classes of paths to a point that
is pushed from it in its tangent direction, as little as one likes. -/
theorem exists_equiv_track {U : Set M.M} (hU : U ∈ approach (a : M.M) (M.direction a)) :
    ∃ b : ↥M.marksᶜ, (b : M.M) ∈ U ∧ ∀ p : M.Point,
      ∃ E : Path.Homotopic.Quotient p.1 b ≃ M.Track p a, ∀ (β : M.Loop p) δ,
        E (β.trans δ) = (E δ).comp β := by
  have := nhdsGT_neBot (0 : ℝ)
  obtain ⟨r, hr⟩ := exists_isSmall a
  obtain ⟨ε, hεU, hε⟩ :=
    (((tendsto_shift hr).eventually_mem hU).and (Ioo_mem_nhdsGT hr.1)).exists
  exact ⟨pushed hr hε, hεU, fun p => ⟨.ofBijective _ (Track.ofPath_bijective hr hε),
    Track.ofPath_trans hr hε⟩⟩

/-- A path that runs straight into a marked point `a` of a chart, along the half-line of the points
`a + r w` with `r > 0`, arrives in `a` if `w` is the tangent direction of `a`, and only then. -/
theorem exists_arrival_iff (γ : Path (p.1 : M.M) a) (hγ : ∀ t < 1, γ t ∉ M.marks)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0)
    (h : ∀ᶠ t in 𝓝[<] (1 : unitInterval), ∃ r : ℝ, 0 < r ∧
      extChartAt (𝓡 2) (a : M.M) (γ t) = extChartAt (𝓡 2) (a : M.M) a + r • w) :
    (∃ δ : M.Arrival p a, δ.1 = γ) ↔
      M.direction a = rayOfNeZero ℝ (show TangentSpace (𝓡 2) (a : M.M) from w) hw := by
  have := nhdsLT_neBot_of_exists_lt (b := (1 : unitInterval)) ⟨0, zero_lt_one⟩
  have hn : Filter.Tendsto (fun t => NormedSpace.normalize
      (extChartAt (𝓡 2) (a : M.M) (γ t) - extChartAt (𝓡 2) (a : M.M) a)) (𝓝[<] (1 : unitInterval))
      (𝓝 (NormedSpace.normalize w)) := by
    refine tendsto_const_nhds.congr' (h.mono fun t ht => ?_)
    obtain ⟨r, hr, e⟩ := ht
    simp only [e, add_sub_cancel_left, NormedSpace.normalize_smul_of_pos hr]
  let v : EuclideanSpace ℝ (Fin 2) := (M.direction a).someVector
  have hv : v ≠ 0 := (M.direction a).someVector_ne_zero
  constructor
  · rintro ⟨δ, rfl⟩
    have hδ := Filter.tendsto_comap_iff.1 (Filter.tendsto_inf.1 δ.2.2).2
    have e : NormedSpace.normalize w = NormedSpace.normalize v := tendsto_nhds_unique hn hδ
    refine (M.direction a).someVector_ray.symm.trans ((ray_eq_iff _ hw).2 ?_)
    change SameRay ℝ v w
    exact sameRay_iff_inv_norm_smul_eq_of_ne hv hw |>.2 e.symm
  · intro e
    refine ⟨⟨γ, hγ, Filter.tendsto_inf.2
      ⟨(γ.continuous.tendsto' 1 _ γ.target).mono_left inf_le_left,
        Filter.tendsto_comap_iff.2 ?_⟩⟩, rfl⟩
    have e' : NormedSpace.normalize v = NormedSpace.normalize w := by
      simp only [v, e]
      exact TorusPoles.normalize_someVector hw
    exact e' ▸ hn

/-- The classes of loops act simply transitively on the tracks of a marked point. -/
theorem existsUnique_comp (γ γ' : M.Track p a) : ∃! β : M.Loop p, γ.comp β = γ' :=
  γ.existsUnique_comp γ'

/-- Every path that arrives in a marked point has exactly one element `μ`. -/
theorem existsUnique_isMeridian (γ : M.Arrival p a) : ∃! μ, γ.IsMeridian μ :=
  γ.existsUnique_isMeridian

/-- The element `μ` of `β γ` is conjugate to that of `γ` by `β`. -/
theorem isMeridian_of_comp {γ γ' : M.Arrival p a} {μ β : M.Loop p} (h : γ.IsMeridian μ)
    (hγ : γ.track.comp β = γ'.track) : γ'.IsMeridian ((β.trans μ).trans β.symm) := by
  rw [Track.isMeridian_iff, ← hγ, Track.meridian_comp, Track.isMeridian_iff.1 h]

/-- The element `μ` winds once around the marked point, against the orientation if its sign is `+`
and along it if its sign is `-`. -/
theorem exists_rises (γ : M.Arrival p a) (α : C(↥M.marksᶜ, Real.Angle)) (ψ : Real.Angle)
    (hα : ∀ᶠ m in 𝓝 (a : M.M), ∀ h : m ∈ M.marksᶜ, α ⟨m, h⟩ = chartAngle (a : M.M) m + ψ) :
    ∃ (β : Path p.1 p.1) (s : ℝ), γ.IsMeridian (.mk β) ∧ Rises α β s
      (s + ((if M.sign a then -1 else 1) * (M.orientation.sign a : ℤ) : ℤ) * (2 * π)) :=
  γ.exists_rises α hα

/-- The identity of a surface is an isomorphism of marked surfaces only if they have the same marked
points with the same tangent directions and signs and the same class of maps. -/
theorem exists_isoOnto_id_iff (M : MarkedSurface X x) (A : Set M.M) (hA) (hA') (v) (s) (g) :
    (∃ f : M.IsoOnto ⟨M.toPointedClosedManifold, A, hA, hA', v, s, g⟩ univ, f.toFun = id) ↔
      (⟨M.toPointedClosedManifold, A, hA, hA', v, s, g⟩ : MarkedSurface X x) = M := by
  constructor
  · rintro ⟨⟨f, _, -, -, -, _, hm, hd, hs, hg⟩, rfl : f = id⟩
    have e : A = M.marks := Set.ext hm
    subst e
    obtain rfl : v = M.direction := funext fun a => by
      have h := hd a
      rw [mfderiv_id] at h
      exact (v a).someVector_ray.symm.trans (((ray_eq_iff _ _).2 h.symm).trans
        (M.direction a).someVector_ray)
    obtain rfl : s = M.sign := funext hs
    have hc (c : BasedMap.HomotopyClass X x ↥M.marksᶜ (Subtype.val ⁻¹' M.basepoints)) (h h') :
        c.comap ⟨fun m : ↥M.marksᶜ => ⟨id m.1, m.2⟩, h⟩ h' = c :=
      Quotient.inductionOn c fun _ => rfl
    obtain rfl : g = M.mapClass := (hc g _ _).symm.trans hg
    rfl
  · intro h
    have H : ∀ N : MarkedSurface X x, N = M →
        ∃ f : M.IsoOnto N univ, HEq f.toFun (id : M.M → M.M) := by
      rintro _ rfl
      exact ⟨.refl _ rfl, .rfl⟩
    obtain ⟨f, hf⟩ := H _ h
    exact ⟨f, eq_of_heq hf⟩

/-- The identity of a surface, marked or not, is no isomorphism to the surface with the opposite
orientation. -/
theorem not_isoOnto_reverse (M : MarkedSurface X x) [Nonempty M.M] :
    ¬ ∃ f : M.IsoOnto { M with orientation := M.orientation.reverse } univ, f.toFun = id := by
  rintro ⟨⟨f, _, -, -, h, -, _, -, -, -⟩, rfl : f = id⟩
  obtain ⟨m⟩ := ‹Nonempty M.M›
  have h1 := h m
  rw [mfderiv_id] at h1
  simp only [ManifoldOrientation.reverse, id_eq, mul_neg, Int.units_mul_self, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, Left.neg_pos_iff] at h1
  exact absurd h1 (not_lt.2 (zero_le_one.trans_eq
    (LinearMap.det_id (M := EuclideanSpace ℝ (Fin 2))).symm))

/-- An isomorphism carries the element `μ` of a path to that of its image. -/
theorem isMeridian_map {U : Set N.M} (f : M.IsoOnto N U) {γ : M.Arrival p a} {μ : M.Loop p}
    (h : γ.IsMeridian μ) : (f.arrival γ).IsMeridian (f.loop μ) :=
  f.isMeridian_map h

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **Example.**  For every loop in `X` and all signs there is a torus with two marked points whose
elements `μ` go to the element of the loop or to its inverse. -/
theorem exists_torus (l : Path x x) (ε : Bool → Bool) :
    ∃ (M : MarkedSurface X x) (p : M.Point) (a : Bool → M.marks) (γ : ∀ e, M.Arrival p (a e)),
      Function.Bijective a ∧ ∀ e, M.sign (a e) = ε e ∧ ∃ μ, (γ e).IsMeridian μ ∧ elem φ μ =
        if ε e = e then φ (.op (FundamentalGroup.fromPath (.mk l))) else
          (φ (.op (FundamentalGroup.fromPath (.mk l))))⁻¹ :=
  ⟨dipole l ε, dipolePoint l ε, pole l ε, straight l ε, pole_bijective l ε, fun e =>
    ⟨congrArg ε (choose_pole l ε e), exists_isMeridian l ε φ e⟩⟩

/-- **Example.**  This torus can be coloured by any two objects of these degrees. -/
theorem exists_colouredTorus (l : Path x x) (ε : Bool → Bool) (g : Bool → G)
    (hg : ∀ e, g e = if ε e = e then φ (.op (FundamentalGroup.fromPath (.mk l))) else
      (φ (.op (FundamentalGroup.fromPath (.mk l))))⁻¹) (U : Bool → C)
    (hU : ∀ e, S.grading.component (g e) (U e)) :
    ∃ (N : ColouredSurface S φ) (p : N.Point) (a : Bool → N.marks) (γ : ∀ e, N.Arrival p (a e)),
      Function.Bijective a ∧ ∀ e, N.sign (a e) = ε e ∧
        (∃ μ, (γ e).IsMeridian μ ∧ elem φ μ = g e) ∧ Nonempty (N.colour (γ e).track ≅ U e) := by
  let E := Equiv.ofBijective _ (pole_bijective l ε)
  let t := E.piCongrLeft (fun a => (dipole l ε).Arrival (dipolePoint l ε) a) (straight l ε)
  have ht (e) : t (pole l ε e) = straight l ε e := E.piCongrLeft_apply_apply _ _ e
  have hE (e) : E.symm (pole l ε e) = e := E.symm_apply_apply e
  have h (e) : ∃ μ, (straight l ε e).IsMeridian μ ∧ elem φ μ = g e := by
    rw [hg]
    exact exists_isMeridian l ε φ e
  refine ⟨.ofTracks (dipole l ε) (fun a => (t a).track) (fun a => U (E.symm a)) ?_,
    dipolePoint l ε, pole l ε, straight l ε, pole_bijective l ε,
    fun e => ⟨congrArg ε (choose_pole l ε e), h e, ⟨?_⟩⟩⟩
  · refine (pole_bijective l ε).2.forall.2 fun e => ?_
    obtain ⟨μ, hμ, he⟩ := h e
    rw [ht, hE, Track.isMeridian_iff.1 hμ, he]
    exact hU e
  · change (S.action.F (elem φ ((t (pole l ε e)).track.quot (straight l ε e).track))).obj
      (U (E.symm (pole l ε e))) ≅ _
    rw [ht, hE]
    exact (S.action.congrIso ((congrArg (elem φ) (Track.quot_self _)).trans
      (elem_refl φ))).app _ ≪≫ S.action.unitIso.app _

/-- An isomorphism preserves the elements of loops. -/
theorem elem_loop {U : Set N.M} (f : M.IsoOnto N U) (β : M.Loop p) : elem φ (f.loop β) = elem φ β :=
  f.elem_loop φ β

/-- The colours along one track of every marked point can be chosen at will in their degrees. -/
theorem exists_colouredSurface (M : MarkedSurface X x) {p : M.marks → M.Point}
    (t : ∀ a, M.Arrival (p a) a) (μ : ∀ a, M.Loop (p a)) (hμ : ∀ a, (t a).IsMeridian (μ a))
    (U : M.marks → C) (hU : ∀ a, S.grading.component (elem φ (μ a)) (U a)) :
    ∃ (N : ColouredSurface S φ) (f : M.IsoOnto N.toMarkedSurface univ),
      ∀ a, Nonempty (N.colour (f.arrival (t a)).track ≅ U a) := by
  refine ⟨.ofTracks M (fun a => (t a).track) U fun a => ?_, .refl M rfl, fun a => ⟨?_⟩⟩
  · rw [Track.isMeridian_iff.1 (hμ a)]
    exact hU a
  · exact (S.action.congrIso ((congrArg (elem φ) (Track.quot_self _)).trans
      (elem_refl φ))).app _ ≪≫ S.action.unitIso.app _

/-- Objects of other degrees than those of the elements `μ` are no colours. -/
theorem exists_colouredSurface_iff (M : MarkedSurface X x) {p : M.marks → M.Point}
    (t : ∀ a, M.Arrival (p a) a) (U : M.marks → C) :
    (∃ (N : ColouredSurface S φ) (f : M.IsoOnto N.toMarkedSurface univ),
      ∀ a, Nonempty (N.colour (f.arrival (t a)).track ≅ U a)) ↔
      ∀ a, ∃ μ, (t a).IsMeridian μ ∧ S.grading.component (elem φ μ) (U a) := by
  constructor
  · rintro ⟨N, f, h⟩ a
    obtain ⟨μ, hμ, -⟩ := existsUnique_isMeridian (t a)
    have hN := N.colour_mem (f.arrival (t a)) _ (isMeridian_map f hμ)
    rw [elem_loop] at hN
    exact ⟨μ, hμ, (S.grading.isClosedUnderIsomorphisms _).of_iso (h a).some hN⟩
  · intro h
    choose μ hμ hU using h
    exact exists_colouredSurface M t μ hμ U hU

variable {K L : ColouredSurface S φ} {U : Set L.M}

/-- There is an isomorphism of coloured surfaces over an isomorphism of marked surfaces if the
colours of one track of every marked point are isomorphic to those of their images. -/
theorem exists_isoOnto_iff (f : K.toMarkedSurface.IsoOnto L.toMarkedSurface U)
    {p : K.marks → K.Point} (t : ∀ a, K.Track (p a) a) :
    (∃ F : K.IsoOnto L U, F.toMarkedIso = f) ↔
      ∀ a, Nonempty (K.colour (t a) ≅ L.colour (f.track (t a))) := by
  constructor
  · rintro ⟨F, rfl⟩ a
    exact ⟨F.colourIso (t a) _ rfl⟩
  · exact fun h => ⟨.ofTracks f t fun a => (h a).some, rfl⟩

/-- Such an isomorphism is determined by the isomorphisms of these colours. -/
theorem isoOnto_ext {F F' : K.IsoOnto L U} (h : F.toMarkedIso = F'.toMarkedIso)
    {p : K.marks → K.Point} (t : ∀ a, K.Track (p a) a)
    (H : ∀ a, HEq (F.colourIso (t a) _ rfl) (F'.colourIso (t a) _ rfl)) : F = F' :=
  ColouredSurface.IsoOnto.ext_of_tracks h t H

variable (S φ) in
/-- Isomorphism is an equivalence relation of coloured surfaces. -/
theorem isomorphic_equivalence :
    Equivalence fun K L : ColouredSurface S φ => Nonempty (K.IsoOnto L univ) :=
  ColouredSurface.isomorphic_equivalence

/-- Two coloured surfaces have a disjoint union. -/
theorem exists_disjointUnion (K L : ColouredSurface S φ) :
    ∃ J : ColouredSurface S φ, Nonempty (K.DisjointUnion L J) :=
  K.exists_disjointUnion L

/-- Two disjoint unions of the same coloured surfaces are isomorphic, compatibly with the
inclusions. -/
theorem disjointUnion_unique {J J' : ColouredSurface S φ} (D : K.DisjointUnion L J)
    (D' : K.DisjointUnion L J') : ∃ f : J.IsoOnto J' univ,
      f.toFun ∘ D.i.toFun = D'.i.toFun ∧ f.toFun ∘ D.j.toFun = D'.j.toFun :=
  D.exists_iso D'

/-- A disjoint union has the marked points of both surfaces. -/
theorem card_marks {J : ColouredSurface S φ} (D : K.DisjointUnion L J) :
    J.marks.ncard = K.marks.ncard + L.marks.ncard := by
  have h : J.marks = D.i.toFun '' K.marks ∪ D.j.toFun '' L.marks := by
    refine Subset.antisymm (fun m hm => ?_) ?_
    · rcases D.isCompl_range.sup_eq_top.symm.subset (mem_univ m) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      exacts [.inl ⟨a, (D.i.mem_marks a).1 hm, rfl⟩, .inr ⟨a, (D.j.mem_marks a).1 hm, rfl⟩]
    · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      exacts [(D.i.mem_marks a).2 ha, (D.j.mem_marks a).2 ha]
  rw [h, ncard_union_eq (D.isCompl_range.disjoint.mono (image_subset_range _ _)
    (image_subset_range _ _)) (K.finite_marks.image _) (L.finite_marks.image _),
    ncard_image_of_injective _ D.i.injective, ncard_image_of_injective _ D.j.injective]

end FurtherTheory.GraphHQFT.SurfaceSanity
