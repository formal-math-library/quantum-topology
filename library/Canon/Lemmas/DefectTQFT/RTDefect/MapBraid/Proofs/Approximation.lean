/-
Piecewise linear approximation of maps of decorated spheres.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.IsoOfMap
import Canon.Lemmas.DefectTQFT.Bord.IsoOfTopIso
import Canon.Lemmas.DefectTQFT.Bord.Proofs.SurfaceApproximation
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Labels
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Transfer
import Canon.Lemmas.PL.Proofs.SphereApproximation.Charts
import Canon.Lemmas.PL.Proofs.SphereApproximation.Homotopy
import Canon.Lemmas.Topology.SphereHomotopyIsotopy

/-!
# Piecewise linear approximation of maps of decorated spheres

A map between decorated spheres becomes piecewise linear after a small map that fixes the vertices
and keeps the labels.  So the ribbon braid of a map that is isotopic to the identity as a map of the
sphere is the ribbon braid of an isomorphism.

## Main results

* `DefectTQFT.StratifiedComplex.exists_piecewiseLinear`: the approximation.
* `DefectTQFT.RTDefect.HasRibbonBraid.exists_iso`: the isomorphism.
-/

open Set Canon Homeomorph ComplementaryLemmas.RTDefect
open scoped unitInterval

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {S S' : StratifiedComplex L 1}

/-- **Piecewise linear approximation.**  A homeomorphism `f` of decorated spheres that carries walls
into vertices and edges is piecewise linear after a map `u` that is isotopic to the identity, fixes
the vertices and keeps the labels and the simplices in the walls.  Off given vertices `u` is
homotopic to the identity, through maps that carry walls to walls. -/
theorem exists_piecewiseLinear (hF : S.Frontier) (c : S.Space ≃ₜ OnePoint ℂ)
    (f : S.Space ≃ₜ S'.Space)
    (hf : ∀ x, (∀ c, S.labelAt x ≠ some ⟨3, c⟩) → (S'.support (f x).1).card ≤ 2) :
    ∃ u : S.Space ≃ₜ S.Space, (∀ x, IsPLAt (u.trans f) x) ∧
      (∀ x v, S.support x.1 = {v} → u x = x) ∧
      (∀ x, (∀ c, S.labelAt x ≠ some ⟨3, c⟩) → S.support (u x).1 = S.support x.1) ∧
      (∀ x, S.labelAt (u x) = S.labelAt x) ∧ IsotopicThrough ⊤ 1 u ∧
      ∀ p : S.Space → Prop, (∀ x, ¬ p x → ∃ v, S.support x.1 = {v}) →
        ∃ G : C(I × {x // p x}, {x // p x}), (∀ x, G (0, x) = x) ∧ (∀ x, (G (1, x)).1 = u x.1) ∧
          ∀ t x, (∀ c, S.labelAt x.1 ≠ some ⟨3, c⟩) →
            ∀ c, S.labelAt (G (t, x)).1 ≠ some ⟨3, c⟩ := by
  classical
  obtain ⟨K, e, hE, -⟩ := S.exists_isFullSubdivision one_pos
  have hK := hE.finite_faces
  have he := hE.apply_eq
  have hfull := hE.convexHull_subset
  set T := S.wallFaces
  have hT : T ⊆ S.faces := fun _ h => h.1
  have hpart (x : S.Space) : (e x : S.vertexFinset → ℝ) ∈ S.part T ↔
      ∀ c, S.labelAt x ≠ some ⟨3, c⟩ := by
    rw [he, coords_mem_part_wallFaces hF]
    rfl
  let W : Set (Finset (S.vertexFinset → ℝ)) := {s ∈ K.faces |
    convexHull ℝ (s : Set (S.vertexFinset → ℝ)) ⊆ S.part T}
  have hWT (y : K.space) : (y : S.vertexFinset → ℝ) ∈ ⋃ s ∈ W, convexHull ℝ ↑s ↔
      (y : S.vertexFinset → ℝ) ∈ S.part T := by
    rw [mem_iUnion₂]
    refine ⟨fun ⟨s, hs, hy⟩ => hs.2 hy, fun hy => ?_⟩
    obtain ⟨s, hs, h⟩ := exists_face_mem_openFace K y.2
    exact ⟨s, ⟨hs, hfull T hT s hs (.inr ⟨y, h, hy⟩)⟩, openFace_subset_convexHull s h⟩
  -- the vertices are vertices of the subdivision
  have hvertex {x : S.Space} {v : ℕ} (hx : S.support x.1 = {v}) :
      {(e x : S.vertexFinset → ℝ)} ∈ K.faces := by
    obtain ⟨s, hs, h⟩ := exists_face_mem_openFace K (e x).2
    have hsub := hfull {{v}} (singleton_subset_iff.2 (hx ▸ x.2.2.2.1)) s hs
      (.inr ⟨_, h, he x ▸ ⟨x, rfl, _, rfl, hx.subset⟩⟩)
    have hs' : s = {(e x : S.vertexFinset → ℝ)} :=
      (K.nonempty_of_mem_faces hs).subset_singleton_iff.1 fun w hw => by
        obtain ⟨y, rfl, _, rfl, hy⟩ := hsub (subset_convexHull ℝ _ hw)
        rw [eq_of_support_eq_singleton ((nonempty_of_mem_faces y.2.2.2.1).subset_singleton_iff.1 hy)
          hx, he]
        exact Finset.mem_singleton_self _
    exact hs' ▸ hs
  let V : Set (S.vertexFinset → ℝ) :=
    {y | ∃ x v, S.support x.1 = {v} ∧ (e x : S.vertexFinset → ℝ) = y}
  have hVK : V ⊆ K.vertices := by
    rintro _ ⟨x, v, hx, rfl⟩
    exact hvertex hx
  have hVs (s) (hs : s ∈ K.faces) : ((s : Set (S.vertexFinset → ℝ)) ∩ V).Subsingleton := by
    rintro _ ⟨ha, a, v, hv, rfl⟩ _ ⟨hb, b, w, hw, rfl⟩
    have hab := hfull {{v}, {w}} (insert_subset (hv ▸ a.2.2.2.1)
      (singleton_subset_iff.2 (hw ▸ b.2.2.2.1))) {(e a : S.vertexFinset → ℝ), (e b).1}
      (K.down_closed hs (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)) (by simp))
      (.inl (by
        rw [Finset.coe_pair]
        exact insert_subset ⟨a, (he a).symm, _, .inl rfl, hv.subset⟩
          (singleton_subset_iff.2 ⟨b, (he b).symm, _, .inr rfl, hw.subset⟩)))
    obtain ⟨x, hx, t, rfl | rfl, hxt⟩ := hab
      (show midpoint ℝ (e a : S.vertexFinset → ℝ) (e b) ∈ _ by
        rw [Finset.coe_pair, convexHull_pair]
        exact midpoint_mem_segment _ _)
    · rw [eq_of_support_eq_singleton ((nonempty_of_mem_faces x.2.2.2.1).subset_singleton_iff.1 hxt)
        hv, ← he, eq_comm, midpoint_eq_left_iff] at hx
      exact hx
    · rw [eq_of_support_eq_singleton ((nonempty_of_mem_faces x.2.2.2.1).subset_singleton_iff.1 hxt)
        hw, ← he, eq_comm, midpoint_eq_right_iff] at hx
      exact hx
  -- small neighbourhoods of the faces
  have : Finite (𝒫 V) :=
    (((hK.preimage Finset.singleton_injective.injOn).subset hVK).finite_subsets).to_subtype
  choose U hU hG using fun M : 𝒫 V => PL.exists_homotopy hK (M := M) (W := W) (M.2.trans hVK)
    (fun s hs => (hVs s hs).anti (inter_subset_inter_right _ M.2)) fun _ h => h.1
  obtain ⟨u, hPL, hvu, hsupp, hlab, -, hsmall⟩ := hE.exists_approximation (by decide) hF
    (PL.isTopologicalManifold_of_onePoint c) (B := ∅) (fun t ht h3 => by
      obtain ⟨ψ, hψ, h⟩ := PL.exists_triangle_chart (e.symm.trans c) ht h3
      refine ⟨univ, e.symm ∘ ψ ∘ Subtype.val, convex_univ, e.symm.isOpenEmbedding.comp
        (hψ.comp isOpen_univ.isOpenEmbedding_subtypeVal), fun x hx => ?_⟩
      obtain ⟨z, hz⟩ := h _ hx
      exact ⟨⟨z, mem_univ z⟩, (congrArg e.symm hz).trans (e.symm_apply_apply x)⟩)
    (by simp) (by simp) (fun x _ => PL.exists_plane_chart c x) f hf (by simp)
    (U := fun s => ⋂ M, U M s) fun s hs => ⟨isOpen_iInter_of_finite fun M => (hU M s hs).1,
      fun x hx => mem_iInter.2 fun M => (hU M s hs).2 x hx⟩
  let u₀ : K.space ≃ₜ K.space := (e.symm.trans u).trans e
  have hue (x : S.Space) : e (u x) = u₀ (e x) := by simp [u₀]
  -- the homotopy
  have hH (p : S.Space → Prop) (hp : ∀ x, ¬ p x → ∃ v, S.support x.1 = {v}) :
      ∃ G : C(I × {x // p x}, {x // p x}), (∀ x, G (0, x) = x) ∧ (∀ x, (G (1, x)).1 = u x.1) ∧
        ∀ t x, (∀ c, S.labelAt x.1 ≠ some ⟨3, c⟩) →
          ∀ c, S.labelAt (G (t, x)).1 ≠ some ⟨3, c⟩ := by
    let M : Set (S.vertexFinset → ℝ) := (fun x => (e x : S.vertexFinset → ℝ)) '' {x | ¬ p x}
    have hM (x : S.Space) : p x ↔ (e x : S.vertexFinset → ℝ) ∉ M :=
      ⟨fun hx ⟨m, hm, h⟩ => hm (e.injective (Subtype.ext h) ▸ hx),
        fun h => by_contra fun hx => h ⟨x, hx, rfl⟩⟩
    have hMV : M ⊆ V := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, _, (hp x hx).choose_spec, rfl⟩
    have hfix (y : K.space) (hy : (y : S.vertexFinset → ℝ) ∈ M) : u₀ y = y := by
      obtain ⟨x, hx, h⟩ := hy
      rw [← Subtype.ext h, ← hue, hvu x _ (hp x hx).choose_spec]
    have hW (y : K.space) (hy : (y : S.vertexFinset → ℝ) ∈ ⋃ s ∈ W, convexHull ℝ ↑s) :
        (u₀ y : S.vertexFinset → ℝ) ∈ ⋃ s ∈ W, convexHull ℝ ↑s := by
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [hWT, hpart] at hy
      rw [hWT, ← hue, hpart]
      exact fun c => (hlab x).trans_ne (hy c)
    obtain ⟨G, hG0, hG1, hGW⟩ := hG ⟨M, hMV⟩ u₀
      (fun s hs x hx => mem_iInter.1 (hsmall s hs (e.symm x) (by simpa using hx)) _) hfix hW
    let ε : {x // p x} ≃ₜ {y : K.space // (y : S.vertexFinset → ℝ) ∉ M} := e.subtype hM
    have hε (y : {y : K.space // (y : S.vertexFinset → ℝ) ∉ M}) : e (ε.symm y).1 = y.1 :=
      congrArg Subtype.val (ε.apply_symm_apply y)
    refine ⟨⟨fun p => ε.symm (G (p.1, ε p.2)), by fun_prop⟩, fun x => ?_, fun x => ?_,
      fun t x hx => (hpart _).1 ?_⟩
    · exact (congrArg ε.symm (hG0 _)).trans (ε.symm_apply_apply x)
    · exact e.injective ((hε _).trans ((hG1 _).trans (hue _).symm))
    · exact hε _ ▸ (hWT _).1 (hGW t _ ((hWT _).2 ((hpart x.1).2 hx)))
  refine ⟨u, hPL, hvu, hsupp, hlab, ?_, hH⟩
  -- the map fixes two vertices, and off these it is homotopic to the identity
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : S.Space, a ≠ b ∧ (∃ v, S.support a.1 = {v}) ∧
      ∃ v, S.support b.1 = {v} := by
    by_contra! h
    have key (x : S.Space) : ∃ v, S.support x.1 = {v} := by
      obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
      refine ⟨v, Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw => ?_⟩⟩
      obtain ⟨a, ha⟩ := exists_support_eq (mem_vertices_of_mem x.2.2.2.1 hv)
      obtain ⟨b, hb⟩ := exists_support_eq (mem_vertices_of_mem x.2.2.2.1 hw)
      by_contra hvw
      refine h a b ?_ ⟨v, ha⟩ w hb
      rintro rfl
      exact hvw (Finset.singleton_injective (hb.symm.trans ha))
    exact h _ _ (c.symm.injective.ne (OnePoint.infty_ne_coe 0)) (key _) _ (key _).choose_spec
  obtain ⟨G, h0, h1, -⟩ := hH (· ∈ ({a, b}ᶜ : Set S.Space)) fun x hx => by
    rcases not_not.1 hx with rfl | rfl
    exacts [ha, hb]
  refine isotopicThrough_top_of_homotopic c hab u (hvu a _ ha.choose_spec)
    (G.comp ⟨fun p => (unitInterval.symm p.1, p.2), by fun_prop⟩) (fun x => ?_) fun x => ?_
  · exact (congrArg (fun t => (G (t, x)).1) unitInterval.symm_zero).trans (h1 x)
  · exact (congrArg (fun t => G (t, x)) unitInterval.symm_one).trans (h0 x)

end DefectTQFT.StratifiedComplex

open CategoryTheory FurtherNotions.RTDefect DefectTQFT.StratifiedComplex
open Braid (BraidGroup)

namespace DefectTQFT.RTDefect

variable {k : Type u} [Field k] {ι : Type (u + 1)} {C : ι → Type (u + 1)}
  [∀ i, Category.{u} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back}

/-- **Isomorphisms with given ribbon braids.**  A map of a decorated sphere to itself that is
isotopic to the identity as a map of the sphere has the ribbon braid of an isomorphism. -/
theorem HasRibbonBraid.exists_iso {f : d.sphere.Space ≃ₜ d.sphere.Space}
    {β : BraidGroup (size d.marks)} {π : Equiv.Perm (Puncture d.marks)} {r : Puncture d.marks → ℤ}
    (H : HasRibbonBraid h f β π r) (hf : f ∈ decoratedGroup d.sphere)
    (hf' : IsotopicThrough ⊤ 1 f) :
    ∃ F : d.sphere.Iso d.sphere, HasRibbonBraid h F.toHomeomorph β π r := by
  have hS := isDefectSphere_sphere h.toEquatorialSphere
  obtain ⟨c⟩ := nonempty_homeomorph_onePoint hS
  obtain ⟨u, hPL, hv, hs, hl, hu', hG⟩ := exists_piecewiseLinear (frontier_sphere d) c f fun x hx =>
    card_le_two_of_mem_wallFaces (by decide) ⟨(f x).2.2.2.1, fun c => (hf.1 x).trans_ne (hx c)⟩
  have hwall {x : d.sphere.Space} {a b : ℕ} (hab : ∃ w, d.sphere.label {a, b} = some ⟨2, w⟩)
      (hx : d.sphere.support x.1 = {a, b}) : d.sphere.support (u x).1 = {a, b} :=
    (hs x (labelAt_ne (by rw [labelAt, hx, hab.choose_spec]) (by decide))).trans hx
  have hu : u ∈ decoratedGroup d.sphere :=
    mem_decoratedGroup (π := id) (fun x => by rw [hl])
      (fun q => ⟨rfl, fun x hx => (hv x _ hx).symm ▸ hx⟩) fun q x₀ _ => ⟨.of_forall hl,
        fun w hw => ⟨w, hw, .rfl, .of_forall fun x hx => hwall hw.2 hx⟩⟩
  have hfu : IsotopicThrough ⊤ 1 (f * u) := by simpa using hf'.mul hu'
  obtain ⟨F, hF⟩ := exists_iso_of_mem_decoratedGroup hS (mul_mem hf hu) hfu hPL
    (isPLAt_symm hPL)
  obtain ⟨G, h0, h1, hGW⟩ := hG
    (fun x => ∀ q : Puncture d.marks, d.sphere.support x.1 ≠ {(d.marks q.1)[q.2]}) fun x hx => by
      push Not at hx
      exact ⟨_, hx.choose_spec⟩
  refine ⟨F, hF ▸ H.trans_of_homotopy (fun q x hx => hv x _ hx) (fun q x₀ _ => .of_forall
    fun x v hv hx => hwall ?_ hx) G h0 h1 fun t x w hw => ?_⟩
  · have hl := (d.isPuncture q.1 q.2).label_ends
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hv
    exact ⟨_, (hl.get hn (hl.length_eq ▸ hn)).1⟩
  · have h3 := hGW t x (labelAt_ne hw (by decide))
    obtain ⟨⟨i, z⟩, hz⟩ := Option.isSome_iff_exists.1 (G (t, x)).1.2.2.2.1
    match i, z, hz with
    | 0, z, _ => exact z.elim
    | 1, z, hz =>
      obtain ⟨q, hq⟩ := exists_puncture d hz
      exact ((G (t, x)).2 q hq).elim
    | 2, z, hz => exact ⟨z, hz⟩
    | 3, z, hz => exact (h3 z hz).elim

end DefectTQFT.RTDefect
