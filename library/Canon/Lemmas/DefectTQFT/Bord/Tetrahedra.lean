/-
Tetrahedra at the triangles of a subcomplex of a triangulated three-manifold.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldLinks
import Canon.Lemmas.DefectTQFT.Bord.StrataAdjacency
import Canon.Lemmas.DefectTQFT.Bord.TopIso
import Canon.Lemmas.DefectTQFT.SmoothBord.OpenPart
import Canon.Lemmas.TopManifold.Double

/-!
# Tetrahedra in triangulated three-manifolds

Where the realisation of a complex is a manifold with boundary of dimension three, every simplex
lies in a tetrahedron, and any two tetrahedra at a simplex are joined there by tetrahedra of which
neighbours share a triangle.  So every part into which a surface cuts the manifold contains a
tetrahedron at a triangle of the surface.

## Main results

* `DefectTQFT.StratifiedComplex.exists_subset_card_eq`
* `DefectTQFT.StratifiedComplex.mem_iff_of_adjacent`
* `DefectTQFT.StratifiedComplex.IsSurfaceComplex.exists_tetrahedron`
-/

open Set Topology Filter SignedModel OrientedStratified
open scoped Manifold

universe u

namespace DefectTQFT.StratifiedComplex

section Star

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {s : Finset ℕ}

/-- Open stars of simplices are connected. -/
theorem isPreconnected_subset_support (hs : s ∈ P.faces) :
    IsPreconnected {x : P.Space | s ⊆ P.support x.1} := by
  obtain ⟨b, hb⟩ := exists_support_eq hs
  refine isPreconnected_of_forall b fun x hx => ?_
  obtain ⟨γ, hγ⟩ := exists_segment x.2.2.2.1 (hb.trans_subset hx) subset_rfl
  have h0 : γ 0 = b := Subtype.ext (by simp [hγ])
  have h1 : γ 1 = x := Subtype.ext (by simp [hγ])
  refine ⟨range γ, ?_, ⟨0, h0⟩, ⟨1, h1⟩, isPreconnected_range γ.continuous⟩
  rintro _ ⟨t, rfl⟩
  rcases eq_or_ne t 0 with rfl | h
  · exact h0 ▸ hb.ge
  rcases eq_or_ne t 1 with rfl | h'
  · rwa [h1]
  · rw [mem_ofPred_eq, support_segment (unitInterval.pos_iff_ne_zero.2 h)
      (unitInterval.lt_one_iff_ne_one.2 h') (hγ t), hb]
    exact Finset.subset_union_left

end Star

variable {L : Fin 4 → Type u} {P : StratifiedComplex L 0} {A S : Set (Finset ℕ)} {r s t : Finset ℕ}

/-- Where the realisation has a chart the points inside tetrahedra are dense. -/
theorem frequently_card_eq_four {x : P.Space}
    (Ψ : OpenPartialHomeomorph P.Space (EuclideanSpace ℝ (Fin 3))) (hx : x ∈ Ψ.source) :
    ∃ᶠ y in 𝓝 x, (P.support y.1).card = 4 := by
  have hι : IsOpenEmbedding fun v : EuclideanSpace ℝ (Fin 3) =>
      (((1 : ℤˣ), ⟨v.ofLp, trivial⟩) : SignedModel (fullSpace 3)) := by
    refine .of_continuous_injective_isOpenMap (by fun_prop) (fun v w h => ?_) fun U hU => ?_
    · exact WithLp.ofLp_injective 2 (congrArg (fun p : SignedModel (fullSpace 3) => p.2.1) h)
    · convert (isOpen_discrete {(1 : ℤˣ)}).prod (hU.preimage ((PiLp.continuous_toLp 2 _).comp
        (continuous_subtype_val (p := (· ∈ fullSpace 3))))) using 1
      ext ⟨σ, v⟩
      refine ⟨?_, fun h => ⟨_, h.2, Prod.ext h.1.symm rfl⟩⟩
      rintro ⟨w, hw, h⟩
      cases h
      exact ⟨rfl, hw⟩
  have hpart : P.underlying.IsPart (3 + 0) (P.underlyingSpace ∘ id) :=
    isPart_underlying IsOpenEmbedding.id
  refine (hpart.frequently_isTop (e := Ψ ≫ₕ hι.toOpenPartialHomeomorph _) ⟨hx, trivial⟩
    (by simp [fullSpace])).mono fun y hy => ?_
  have h := hpart.card_eq hy
  rwa [FieldTheoryResults.RTDefect.support_underlying] at h

/-- Simplices have at most four vertices. -/
theorem card_le_four (hs : s ∈ P.faces) : s.card ≤ 4 := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hs)
  have := P.card_le hx
  omega

variable (hP : ∀ x : P.Space,
  ∃ Φ : OpenPartialHomeomorph P.Space (EuclideanHalfSpace 3), x ∈ Φ.source)

include hP

/-- Every simplex lies in a tetrahedron. -/
theorem exists_subset_card_eq (hs : s ∈ P.faces) : ∃ t ∈ P.faces, s ⊆ t ∧ t.card = 4 := by
  obtain ⟨x, rfl⟩ := exists_support_eq hs
  obtain ⟨O, hOx, hO, hxO⟩ := mem_nhds_iff.1 (eventually_support_subset x)
  obtain ⟨y, hyO, hy⟩ :=
    (TopManifold.dense_compl_boundary_of_forall_exists_chart hP).inter_open_nonempty O hO ⟨x, hxO⟩
  obtain ⟨Φ, hΦ⟩ := hP y
  obtain ⟨Ψ, hΨ⟩ | ⟨Ψ, hΨ, h0⟩ := TopManifold.exists_chart_of_mem_source Φ hΦ
  · obtain ⟨z, hz, hzO⟩ := ((frequently_card_eq_four Ψ hΨ).and_eventually (hO.mem_nhds hyO)).exists
    exact ⟨_, z.2.2.2.1, hOx hzO, hz⟩
  · exact absurd ((TopManifold.mem_boundary_iff_of_mem_source Ψ hΨ).2 h0) hy

/-- **Strong connectivity.**  A class of tetrahedra that contains with a tetrahedron at the simplex
`r` all those that share with it a triangle at `r` contains all tetrahedra at `r` or none. -/
theorem mem_iff_of_adjacent
    (hS : ∀ f ∈ P.faces, r ⊆ f → f.card = 3 → ∀ s ∈ P.faces, ∀ t ∈ P.faces, s.card = 4 →
      t.card = 4 → f ⊆ s → f ⊆ t → s ∈ S → t ∈ S)
    (hr : r ∈ P.faces) (hs : s ∈ P.faces) (ht : t ∈ P.faces) (hs4 : s.card = 4) (ht4 : t.card = 4)
    (hrs : r ⊆ s) (hrt : r ⊆ t) : s ∈ S ↔ t ∈ S := by
  induction h : 4 - r.card using Nat.strong_induction_on generalizing r s t with
  | _ k ih =>
  subst h
  have hr4 := card_le_four hr
  obtain hr2 | hr3 | hr4 : r.card ≤ 2 ∨ r.card = 3 ∨ r.card = 4 := by omega
  · -- the simplices in tetrahedra of the class
    let S' : Set (Finset ℕ) := {f | ∃ s ∈ P.faces, s.card = 4 ∧ f ⊆ s ∧ s ∈ S}
    have hmem : ∀ {s}, s ∈ P.faces → s.card = 4 → (s ∈ S' ↔ s ∈ S) := fun {s} hs hs4 =>
      ⟨fun ⟨t, ht, ht4, hst, htS⟩ => Finset.eq_of_subset_of_card_le hst (by omega) ▸ htS,
        fun hS => ⟨s, hs, hs4, subset_rfl, hS⟩⟩
    obtain ⟨x, rfl⟩ := exists_support_eq hr
    obtain ⟨Φ, hΦ⟩ := hP x
    rw [← hmem hs hs4, ← hmem ht ht4]
    refine mem_iff_of_chart le_rfl Φ hΦ hr2 (fun f hf f' hf' hxf hff' => ⟨?_, ?_⟩) hs ht
      (hrs.ssubset_of_ne fun h => by rw [h] at hr2; omega)
      (hrt.ssubset_of_ne fun h => by rw [h] at hr2; omega)
    · rintro ⟨s, hs, hs4, hfs, hsS⟩
      obtain ⟨t, ht, hft, ht4⟩ := exists_subset_card_eq hP hf'
      refine ⟨t, ht, ht4, hft, (ih _ ?_ (fun g hg hfg => hS g hg (hxf.subset.trans hfg)) hf hs ht
        hs4 ht4 hfs (hff'.trans hft) rfl).1 hsS⟩
      have := Finset.card_lt_card hxf
      omega
    · rintro ⟨s, hs, hs4, hfs, hsS⟩
      exact ⟨s, hs, hs4, hff'.trans hfs, hsS⟩
  · exact ⟨hS r hr subset_rfl hr3 s hs t ht hs4 ht4 hrs hrt,
      hS r hr subset_rfl hr3 t ht s hs ht4 hs4 hrt hrs⟩
  · rw [← Finset.eq_of_subset_of_card_le hrs (by omega),
      ← Finset.eq_of_subset_of_card_le hrt (by omega)]

/-- Every part into which a surface cuts a three-manifold contains a tetrahedron at a triangle of
the surface. -/
theorem IsSurfaceComplex.exists_tetrahedron (hA : P.IsSurfaceComplex A) {x : P.Space}
    (hx : P.support x.1 ∉ A) : ∃ f ∈ A, f.card = 3 ∧ ∃ s ∈ P.faces, s.card = 4 ∧ f ⊆ s ∧
      ∀ y : P.Space, P.support y.1 = s →
        y ∈ connectedComponentIn {y : P.Space | P.support y.1 ∉ A} x := by
  let C := connectedComponentIn {y : P.Space | P.support y.1 ∉ A} x
  by_contra! hcon
  -- open stars of simplices outside the surface lie in one part
  have hstar : ∀ {f}, f ∈ P.faces → f ∉ A → ∀ {y z : P.Space}, f ⊆ P.support y.1 →
      f ⊆ P.support z.1 → y ∈ C → z ∈ C := fun {f} hf hfA {y z} hy hz hyC => by
    have h := (isPreconnected_subset_support hf).subset_connectedComponentIn hy
      (F := {y : P.Space | P.support y.1 ∉ A}) fun w hw hwA =>
        hfA (hA.mem_of_subset _ hwA f hw (nonempty_of_mem_faces hf))
    rw [← connectedComponentIn_eq hyC] at h
    exact h hz
  let S : Set (Finset ℕ) := {s | ∀ y : P.Space, P.support y.1 = s → y ∈ C}
  have hadj : ∀ r, ∀ f ∈ P.faces, r ⊆ f → f.card = 3 → ∀ s ∈ P.faces, ∀ t ∈ P.faces, s.card = 4 →
      t.card = 4 → f ⊆ s → f ⊆ t → s ∈ S → t ∈ S := by
    intro r f hf _ hf3 s hs t ht hs4 ht4 hfs hft hsS z hz
    obtain ⟨y, hy⟩ := exists_support_eq hs
    refine hstar hf (fun hfA => ?_) (hy.symm ▸ hfs) (hz.symm ▸ hft) (hsS y hy)
    obtain ⟨w, hw, hwC⟩ := hcon f hfA hf3 s hs hs4 hfs
    exact hwC (hsS w hw)
  -- the union of the tetrahedra in this part
  let Y : Set P.Space := {y | ∃ s ∈ P.faces, s.card = 4 ∧ P.support y.1 ⊆ s ∧ s ∈ S}
  have hall : ∀ y ∈ Y, ∀ t ∈ P.faces, t.card = 4 → P.support y.1 ⊆ t → t ∈ S :=
    fun y ⟨s, hs, hs4, hys, hsS⟩ t ht ht4 hyt =>
      (mem_iff_of_adjacent hP (hadj _) y.2.2.2.1 hs ht hs4 ht4 hys hyt).1 hsS
  have hY : IsClopen Y := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun y hy => ?_⟩, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    · filter_upwards [eventually_support_subset y] with z hz ⟨s, hs, hs4, hzs, hsS⟩
      exact hy ⟨s, hs, hs4, hz.trans hzs, hsS⟩
    · filter_upwards [eventually_support_subset y] with z hz
      obtain ⟨t, ht, hzt, ht4⟩ := exists_subset_card_eq hP z.2.2.2.1
      exact ⟨t, ht, ht4, hzt, hall y hy t ht ht4 (hz.trans hzt)⟩
  have hxY : x ∈ Y := by
    obtain ⟨s, hs, hxs, hs4⟩ := exists_subset_card_eq hP x.2.2.2.1
    exact ⟨s, hs, hs4, hxs, fun y hy => hstar x.2.2.2.1 hx subset_rfl (hy.symm ▸ hxs)
      (mem_connectedComponentIn hx)⟩
  obtain ⟨y, hyx, hyA⟩ := hA.exists_mem_component x
  obtain ⟨f, hf, hyf, hf3⟩ := hA.exists_triangle _ hyA
  obtain ⟨t, ht, hft, ht4⟩ := exists_subset_card_eq hP (hA.subset_faces hf)
  obtain ⟨w, hw, hwC⟩ := hcon f hf hf3 t ht ht4 hft
  exact hwC (hall y (hY.connectedComponent_subset hxY hyx) t ht ht4 (hyf.trans hft) w hw)

end DefectTQFT.StratifiedComplex
