/-
Dehn fillings of Seifert fibred spaces in manifolds without thin covers.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Domain
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Filling
import Canon.Bridge.Proofs.Manifold3.GraphFilling.Domain
import Canon.Bridge.Proofs.Manifold3.GraphFilling.MeridianFibre
import Canon.Lemmas.Manifold3.BoundaryComponent
import Canon.Lemmas.NormalSurfaces.TorusFamily.FibredGluing
import Canon.Manifold3.TorusDecomposition.Proofs.TubeFill

/-!
# Fillings of Seifert fibred spaces

A closed orientable 3-manifold without torsion in its group and without thin cover by sets with
null-homotopic inclusions that is a union of a connected Seifert fibred domain bounded by collared
tori and solid tori on their outer sides is Seifert fibred.

Route: a solid torus on whose boundary the fibres wind around the core takes a fibred solid torus,
and these are glued to the domain. If none is left the manifold is Seifert fibred; otherwise the
meridians of those left are fibres, which is impossible.

## Main results

* `Manifold3.GraphFilling.nonempty_seifertFibration_of_seifert_filling`
-/

noncomputable section

open Set Function Topology Metric
open Canon (SolidTorus IsTube)
open scoped Manifold

namespace Manifold3.GraphFilling

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace X]
  [ConnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) 1 X]

/-- **Fillings of Seifert fibred spaces.** A manifold without torsion and without thin covers by
sets with null-homotopic inclusions made up of a connected Seifert fibred domain bounded by
collared tori and solid tori outside it is Seifert fibred. -/
theorem nonempty_seifertFibration_of_seifert_filling (hor : Manifold.IsOrientableB (𝓡 3) X)
    (htf : ∀ (y : X) (g : FundamentalGroup X y), IsOfFinOrder g → g = 1)
    (hthin : ∀ (n : ℕ) (U : Fin n → Set X), (∀ a, IsOpen (U a)) → (∀ x, ∃ a, x ∈ U a) →
      (∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅) →
      (∀ a, (⟨Subtype.val, continuous_subtype_val⟩ : C(U a, X)).Nullhomotopic) → False)
    {ι : Type*} [Finite ι] {C : Set X} (hC : IsClosed C) (hCc : IsPreconnected C)
    (hne : C.Nonempty) (S : SeifertFibration C) {e : ι → Canon.Torus × ℝ → X}
    (he : ∀ i, IsOpenEmbedding (e i)) (hside : ∀ i p, e i p ∈ C ↔ p.2 ≤ 0)
    (hdis : Pairwise fun i k =>
      Disjoint (range fun x => e i (x, 0)) (range fun x => e k (x, 0)))
    (hfr : frontier C ⊆ ⋃ i, range fun x => e i (x, 0)) (σ : ι → SolidTorus → X)
    (hσ : ∀ i, IsTube (σ i))
    (hσb : ∀ i, σ i '' range SolidTorus.boundaryMap = range fun x => e i (x, 0))
    (hσs : ∀ i p, e i p ∈ range (σ i) ↔ 0 ≤ p.2) : Nonempty (SeifertFibration X) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨hσd, hcov, hint⟩ :=
    CompressibleTorus.exists_filling_of_tubes hC hCc hne he hside hdis hfr σ hσ hσb hσs
  have hX : Manifold3.IsOrientableManifold X := isOrientableManifold_of_charted hor
  have hN : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)), x ∈ φ.source :=
    fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  set lev : ι → Set X := fun i => range fun x => e i (x, 0) with hlev
  -- the tubes in the coordinates of fibred solid tori
  let τ : ι → C(closedBall (0 : ℂ) 1 × Circle, X) := fun i =>
    ⟨fun p => σ i (p.2, p.1), (hσ i).isEmbedding.continuous.comp (by fun_prop)⟩
  have hτinj : ∀ i, Injective (τ i) := fun i =>
    (hσ i).isEmbedding.injective.comp Prod.swap_injective
  have hτ : ∀ i, IsClosedEmbedding (τ i) := fun i => (τ i).continuous.isClosedEmbedding (hτinj i)
  have hτr : ∀ i, range (τ i) = range (σ i) := fun i => Prod.swap_surjective.range_comp (σ i)
  have hτd : Pairwise fun i k => Disjoint (range (τ i)) (range (τ k)) := fun i k hik => by
    simp only [hτr]
    exact hσd hik
  have hτlev : ∀ i p, τ i p ∈ lev i ↔ ‖(p.1 : ℂ)‖ = 1 := fun i p => by
    simp only [hlev]
    rw [← hσb i]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, hq⟩
      have h : SolidTorus.boundaryMap t = (p.2, p.1) := (hσ i).isEmbedding.injective hq
      have h1 : (p.1 : ℂ) = (t.2 : ℂ) := (congrArg (fun z : SolidTorus => (z.2 : ℂ)) h).symm
      rw [h1]
      exact Circle.norm_coe _
    · intro hp
      exact ⟨_, ⟨(p.2, ⟨p.1, mem_sphere_zero_iff_norm.2 hp⟩), rfl⟩, rfl⟩
  have hCτ : ∀ i, C ∩ range (τ i) = lev i := fun i => by
    rw [hτr]
    exact hint i
  have hlevC : ∀ i, lev i ⊆ C := fun i => (hCτ i).symm ▸ inter_subset_left
  have hlevτ : ∀ i, lev i ⊆ range (τ i) := fun i => (hCτ i).symm ▸ inter_subset_right
  have hmeet : ∀ i p, τ i p ∈ C ↔ ‖(p.1 : ℂ)‖ = 1 := fun i p =>
    ⟨fun h => (hτlev i p).1 ((hCτ i).subset ⟨h, mem_range_self p⟩),
      fun h => hlevC i ((hτlev i p).2 h)⟩
  -- the boundary of the domain and the fibres on its tori
  have hbd : ∀ c : C, c ∈ TopManifold.boundary 3 C ↔ ∃ i, (c : X) ∈ range (τ i) := by
    intro c
    have h := CompressibleTorus.boundary_of_collars hN (C := C)
      (e := fun i p => e i ((p.1, p.2.1), p.2.2))
      (fun i => (he i).comp (Homeomorph.prodAssoc Circle Circle ℝ).symm.isOpenEmbedding)
      (fun i p => hside i _) hfr
    rw [h, mem_preimage, mem_iUnion]
    exact exists_congr fun i =>
      ⟨fun hc => hlevτ i hc, fun hc => (hCτ i).subset ⟨c.2, hc⟩⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  let bd : ι → Circle × Circle → C := fun i a =>
    ⟨τ i (SolidTorusExtension.circleToDisc a.1, a.2), (hmeet i _).2 (Circle.norm_coe a.1)⟩
  have hcd : Continuous SolidTorusExtension.circleToDisc :=
    continuous_subtype_val.subtype_mk _
  have hbdc : ∀ i, Continuous (bd i) := fun i =>
    ((τ i).continuous.comp ((hcd.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  have hbdi : ∀ i, Injective (bd i) := fun i a b h => by
    have h' := hτinj i (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Subtype.val (congrArg Prod.fst h') :))
      (congrArg Prod.snd h' :)
  have hbdmem : ∀ i (c : C), (c : X) ∈ range (τ i) → c ∈ range (bd i) := by
    rintro i c ⟨p, hp⟩
    have h : ‖(p.1 : ℂ)‖ = 1 := (hmeet i p).1 (hp ▸ c.2)
    refine ⟨(⟨p.1, mem_sphere_zero_iff_norm.2 h⟩, p.2), Subtype.ext ?_⟩
    exact (congrArg (τ i) (Prod.ext (Subtype.ext rfl) rfl)).trans hp
  have hcoord : ∀ i, ∃ φ : Circle × Circle ≃ₜ Circle × Circle,
      (∀ a b, S.fibres.r (bd i (φ a)) (bd i (φ b)) ↔ a.1 = b.1) ∧
      ∀ (c : C) a, S.fibres.r c (bd i a) → c ∈ range (bd i) := by
    intro i
    obtain ⟨z, hz, hrange⟩ := exists_eq_component_of_torus (hbdc i) (hbdi i)
      (range_subset_iff.2 fun a => (hbd _).2 ⟨i, mem_range_self _⟩)
    let ψ : Circle × Circle ≃ₜ connectedComponentIn (TopManifold.boundary 3 C) z :=
      ((hbdc i).isClosedEmbedding (hbdi i)).isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hrange)
    obtain ⟨h, hh⟩ := NormalSurfaces.TorusFamily.exists_homeomorph_fibres S hz ⟨ψ.symm⟩
    refine ⟨h.trans ψ.symm, fun a b => ?_, fun c a hca => hrange ▸
      NormalSurfaces.TorusFamily.mem_connectedComponentIn_boundary_of_rel S
        (hrange ▸ mem_range_self a) hca⟩
    have hψ : ∀ v, bd i (ψ.symm v) = (v : C) := fun v =>
      congrArg Subtype.val (ψ.apply_symm_apply v)
    simpa only [Homeomorph.trans_apply, hψ] using hh a b
  choose φ hφ hφs using hcoord
  -- the tubes around whose cores the fibres wind
  let d : ι → ℤ := fun i => Circle.degree (ContinuousMap.snd.comp
    ((φ i : C(Circle × Circle, Circle × Circle)).comp Torus.loopSnd))
  have hgood : ∀ i : {i // d i ≠ 0}, ∃ p q : ℤ, IsCoprime p q ∧ q ≠ 0 ∧
      ∃ E : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle, ∀ x y,
        fibredSolidTorus p q
          (E (SolidTorusExtension.circleToDisc (φ i x).1, (φ i x).2))
          (E (SolidTorusExtension.circleToDisc (φ i y).1, (φ i y).2)) ↔ x.1 = y.1 := fun i =>
    NormalSurfaces.TorusFamily.exists_fibredSolidTorus_of_boundary (φ i) i.2
  choose p q hpq hq E hE using hgood
  set B : Set X := ⋃ i : {i // d i ≠ 0}, range (τ i) with hB
  set Y : Set X := C ∪ B with hY
  have hτclosed : ∀ i, IsClosed (range (τ i)) := fun i => (hτ i).isClosed_range
  have hBc : IsClosed B := isClosed_iUnion_of_finite fun i => hτclosed i
  have hYc : IsClosed Y := hC.union hBc
  have huniq : ∀ {i k : ι} {z : X}, z ∈ range (τ i) → z ∈ range (τ k) → i = k :=
    fun hi hk => by_contra fun hik => disjoint_left.1 (hτd hik) hi hk
  let eC : ι → Circle × Circle × ℝ → X := fun i p => e i ((p.1, p.2.1), p.2.2)
  let eB : {i // d i ≠ 0} → Circle × Circle × ℝ → X :=
    fun i p => e i ((p.1, p.2.1), -p.2.2)
  let eY : {i // d i = 0} → Circle × Circle × ℝ → X := fun i => eC i
  have heC : ∀ i, IsOpenEmbedding (eC i) := fun i =>
    (he i).comp (Homeomorph.prodAssoc Circle Circle ℝ).symm.isOpenEmbedding
  have heB : ∀ i, IsOpenEmbedding (eB i) := fun i =>
    (he i).comp (((Homeomorph.refl Circle).prodCongr
      ((Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ))).trans
        (Homeomorph.prodAssoc Circle Circle ℝ).symm).isOpenEmbedding
  have hfC : frontier C = ⋃ i, lev i :=
    CompressibleTorus.frontier_eq_levels heC (fun i _ => hside i _) hfr
  have hsideB : ∀ (i : {i // d i ≠ 0}) z, eB i z ∈ B ↔ z.2.2 ≤ 0 := by
    refine fun i z => ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, ?_⟩⟩
    · by_contra hlt
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      have hO : IsOpen (e i '' {w | w.2 < 0}) :=
        (he i).isOpenMap _ (isOpen_lt continuous_snd continuous_const)
      have hi : eB i z ∈ interior C := interior_maximal
        (image_subset_iff.2 fun w hw => (hside i w).2 (le_of_lt hw)) hO
        ⟨_, neg_lt_zero.2 (not_le.1 hlt), rfl⟩
      exact (hfC.ge (mem_iUnion.2 ⟨k, (hCτ k).subset ⟨interior_subset hi, hk⟩⟩)).2 hi
    · rw [hτr]
      exact (hσs i _).2 (neg_nonneg.2 h)
  have hfB : frontier B ⊆ ⋃ i, range fun q : Circle × Circle => eB i (q.1, q.2, 0) := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hBc.frontier_subset hz)
    have hzf : z ∈ frontier (range (σ i)) := ⟨subset_closure (hτr i ▸ hi), fun hint =>
      hz.2 (interior_mono (subset_iUnion_of_subset i (hτr i).ge) hint)⟩
    obtain ⟨x, rfl⟩ := (hσb i).subset ((CompressibleTorus.tube_region (hσ i)).2.2.1 hzf)
    exact mem_iUnion.2 ⟨i, (x.1, x.2), by simp [eB]⟩
  have hflatB := CompressibleTorus.isFlatSideAt_of_collars heB hsideB hfB
  have hBor : Manifold3.IsOrientableManifold B := isOrientableManifold_of_flatSide hflatB hX
  have hbdB : ∀ b : B, b ∈ TopManifold.boundary 3 B ↔
      ∃ i : {i // d i ≠ 0}, (b : X) ∈ lev i := by
    intro b
    rw [CompressibleTorus.boundary_of_collars hN heB hsideB hfB, mem_preimage, mem_iUnion]
    exact exists_congr fun i => by simp [eB, hlev]
  -- the fibred solid tori
  let r : Setoid B :=
    { r := fun a b => ∃ (i : {i // d i ≠ 0}) (x y : closedBall (0 : ℂ) 1 × Circle),
        τ i x = a ∧ τ i y = b ∧ fibredSolidTorus (p i) (q i) (E i x) (E i y)
      iseqv :=
        { refl := fun a => by
            obtain ⟨i, x, hx⟩ := mem_iUnion.1 a.2
            exact ⟨i, x, x, hx, hx, Setoid.refl' _ _⟩
          symm := fun ⟨i, x, y, hx, hy, h⟩ => ⟨i, y, x, hy, hx, Setoid.symm' _ h⟩
          trans := by
            rintro a b c ⟨i, x, y, hx, hy, h⟩ ⟨k, y', z, hy', hz, h'⟩
            obtain rfl : i = k := Subtype.ext (huniq ⟨y, hy⟩ ⟨y', hy'⟩)
            obtain rfl : y = y' := hτinj i (hy.trans hy'.symm)
            exact ⟨i, x, z, hx, hz, Setoid.trans' _ h h'⟩ } }
  have hr : ∀ (i : {i // d i ≠ 0}) x y (a b : B), τ i x = a → τ i y = b →
      (r a b ↔ fibredSolidTorus (p i) (q i) (E i x) (E i y)) := by
    refine fun i x y a b hx hy => ⟨?_, fun h => ⟨i, x, y, hx, hy, h⟩⟩
    rintro ⟨k, x', y', hx', hy', h⟩
    obtain rfl : i = k := Subtype.ext (huniq ⟨x, hx⟩ ⟨x', hx'⟩)
    obtain rfl : x = x' := hτinj i (hx.trans hx'.symm)
    obtain rfl : y = y' := hτinj i (hy.trans hy'.symm)
    exact h
  have hrsame : ∀ (i : {i // d i ≠ 0}) (a b : B), r a b → (a : X) ∈ range (τ i) →
      (b : X) ∈ range (τ i) := by
    rintro i a b ⟨k, x, y, hx, hy, -⟩ ha
    obtain rfl : i = k := Subtype.ext (huniq ha ⟨x, hx⟩)
    exact ⟨y, hy⟩
  have hloc : ∀ a : B, ∃ (N : Set B) (p q : ℤ) (f : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | r.r y a} ∧ (∀ a ∈ N, ∀ b, r.r a b → b ∈ N) ∧ IsCoprime p q ∧
        q ≠ 0 ∧ ∀ a b : N, r.r a b ↔ (fibredSolidTorus p q).r (f a) (f b) := by
    intro a
    obtain ⟨i, hi⟩ := mem_iUnion.1 a.2
    let g : closedBall (0 : ℂ) 1 × Circle → B := fun x =>
      ⟨τ i x, mem_iUnion.2 ⟨i, mem_range_self x⟩⟩
    have hg : IsEmbedding g := (((τ i).continuous).subtype_mk _).isClosedEmbedding
      (fun x y h => hτinj i (congrArg Subtype.val h)) |>.isEmbedding
    have hgr : range g = {b : B | (b : X) ∈ range (τ i)} := Set.ext fun b =>
      ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    have hopen : IsOpen (range g) := by
      have hcl : IsClosed (⋃ k : {k : {i // d i ≠ 0} // k ≠ i}, range (τ k.1)) :=
        isClosed_iUnion_of_finite fun k => hτclosed k.1
      have heq : range g =
          Subtype.val ⁻¹' (⋃ k : {k : {i // d i ≠ 0} // k ≠ i}, range (τ k.1))ᶜ := by
        rw [hgr]
        ext b
        refine ⟨fun hb hb' => ?_, fun hb => ?_⟩
        · obtain ⟨k, hk⟩ := mem_iUnion.1 hb'
          exact k.2 (Subtype.ext (huniq hk hb))
        · obtain ⟨k, hk⟩ := mem_iUnion.1 b.2
          by_contra hbi
          exact hb (mem_iUnion.2 ⟨⟨k, fun h => hbi (h ▸ hk)⟩, hk⟩)
      exact heq ▸ hcl.isOpen_compl.preimage continuous_subtype_val
    refine ⟨range g, p i, q i, hg.toHomeomorph.symm.trans (E i), hopen.mem_nhdsSet.2 ?_,
      fun b hb c hbc => ?_, hpq i, hq i, fun b c => ?_⟩
    · rw [hgr]
      exact fun y hy => hrsame i a y (r.symm hy) hi
    · rw [hgr] at hb ⊢
      exact hrsame i b c hbc hb
    · exact hr i _ _ _ _
        (congrArg (fun z : range g => ((z : B) : X)) (hg.toHomeomorph.apply_symm_apply b))
        (congrArg (fun z : range g => ((z : B) : X)) (hg.toHomeomorph.apply_symm_apply c))
  let SB : SeifertFibration B := SeifertFibration.ofLocalModels hBor r hloc
  -- the glued fibration
  have hsideY : ∀ (i : {i // d i = 0}) z, eY i z ∈ Y ↔ z.2.2 ≤ 0 := by
    refine fun i z => ⟨fun h => ?_, fun h => Or.inl ((hside i _).2 h)⟩
    rcases h with h | h
    · exact (hside i _).1 h
    · by_contra hlt
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact k.2 (huniq hk (by rw [hτr]; exact (hσs i _).2 (not_le.1 hlt).le) ▸ i.2)
  have hfY : frontier Y ⊆ ⋃ i, range fun q : Circle × Circle => eY i (q.1, q.2, 0) := by
    intro z hz
    obtain ⟨i, hi⟩ : ∃ i : {i // d i = 0}, z ∈ range (τ i) := by
      by_contra hno
      push Not at hno
      refine hz.2 (interior_maximal ?_
        (isClosed_iUnion_of_finite fun i : {i // d i = 0} => hτclosed i).isOpen_compl
        fun h => by
          obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact hno i hi)
      intro w hw
      rcases hcov.ge (mem_univ w) with h | h
      · exact Or.inl h
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        rw [← hτr] at hk
        exact Or.inr (mem_iUnion.2 ⟨⟨k, fun h0 => hw (mem_iUnion.2 ⟨⟨k, h0⟩, hk⟩)⟩, hk⟩)
    rcases hYc.frontier_subset hz with h | h
    · obtain ⟨x, rfl⟩ := (hCτ i).subset ⟨h, hi⟩
      exact mem_iUnion.2 ⟨i, (x.1, x.2), rfl⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact absurd (huniq hi hk ▸ i.2) k.2
  have hflatY := CompressibleTorus.isFlatSideAt_of_collars (fun i => heC _) hsideY hfY
  have hYor : Manifold3.IsOrientableManifold Y := isOrientableManifold_of_flatSide hflatY hX
  let A' : Set Y := Subtype.val ⁻¹' C
  let B' : Set Y := Subtype.val ⁻¹' B
  let gA : A' ≃ₜ C :=
    { toFun := fun a => ⟨((a : Y) : X), a.2⟩
      invFun := fun c => ⟨⟨c, Or.inl c.2⟩, c.2⟩
      left_inv := fun a => rfl
      right_inv := fun c => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let gB : B' ≃ₜ B :=
    { toFun := fun a => ⟨((a : Y) : X), a.2⟩
      invFun := fun c => ⟨⟨c, Or.inr c.2⟩, c.2⟩
      left_inv := fun a => rfl
      right_inv := fun c => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hbdA' : ∀ a : A', a ∈ TopManifold.boundary 3 A' ↔
      ∃ i, ((a : Y) : X) ∈ range (τ i) := fun a =>
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) gA.isOpenEmbedding a).symm.trans
      (hbd (gA a))
  have hbdB' : ∀ a : B', a ∈ TopManifold.boundary 3 B' ↔
      ∃ i : {i // d i ≠ 0}, ((a : Y) : X) ∈ lev i := fun a =>
    (TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) gB.isOpenEmbedding a).symm.trans
      (hbdB (gB a))
  have hkey : ∀ (a : C) (a' : B), (a : X) = a' →
      ∃ (i : {i // d i ≠ 0}) (u : Circle × Circle), bd i (φ i u) = a ∧
        τ i (SolidTorusExtension.circleToDisc (φ i u).1, (φ i u).2) = a' := by
    intro a a' haa'
    obtain ⟨i, hi⟩ := mem_iUnion.1 a'.2
    obtain ⟨v, hv⟩ := hbdmem i a (haa' ▸ hi)
    exact ⟨i, (φ i).symm v, by rw [Homeomorph.apply_symm_apply, hv],
      by rw [Homeomorph.apply_symm_apply]; exact (congrArg Subtype.val hv).trans haa'⟩
  obtain ⟨SY, hSA, hSB, -⟩ := NormalSurfaces.TorusFamily.exists_seifertFibration_union hYor
    (A := A') (B := B') (hC.preimage continuous_subtype_val)
    (hBc.preimage continuous_subtype_val) (Set.ext fun y => iff_of_true y.2 trivial)
    (S.map gA.symm) (SB.map gB.symm)
    (fun x y x' y' hx hy => by
      have hx' : ((x : Y) : X) = ((x' : Y) : X) := congrArg Subtype.val hx
      have hy' : ((y : Y) : X) = ((y' : Y) : X) := congrArg Subtype.val hy
      obtain ⟨i, u, hu, hu'⟩ := hkey (gA x) (gB x') hx'
      obtain ⟨k, v, hv, hv'⟩ := hkey (gA y) (gB y') hy'
      show S.fibres.r (gA x) (gA y) ↔ r.r (gB x') (gB y')
      constructor
      · intro h
        obtain ⟨w, hw⟩ := hφs i (gA y) (φ i u) (hu.symm ▸ S.fibres.symm h)
        obtain rfl : i = k := Subtype.ext (huniq (z := ((y : Y) : X))
          ⟨_, congrArg Subtype.val hw⟩ ⟨_, congrArg Subtype.val hv⟩)
        exact (hr i _ _ _ _ hu' hv').2 ((hE i u v).2 ((hφ i u v).1 (by rwa [hu, hv])))
      · intro h
        obtain rfl : i = k := Subtype.ext (huniq (z := ((y' : Y) : X))
          (hrsame i _ _ h ⟨_, hu'⟩) ⟨_, hv'⟩)
        rw [← hu, ← hv]
        exact (hφ i u v).2 ((hE i u v).1 ((hr i _ _ _ _ hu' hv').1 h)))
    (fun x hx => by
      obtain ⟨i, u, hu, -⟩ := hkey (gA x) ⟨_, hx⟩ rfl
      refine ⟨(hbdA' x).2 ⟨i, _, congrArg Subtype.val hu⟩, ?_⟩
      refine mem_nhdsWithin.2 ⟨{a : A' | ((a : Y) : X) ∉ ⋃ k : {k // d k = 0}, range (τ k)},
        (isClosed_iUnion_of_finite fun k : {k // d k = 0} => hτclosed k).isOpen_compl.preimage
          (continuous_subtype_val.comp continuous_subtype_val), fun h => ?_, ?_⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact i.2 (huniq hk ⟨_, congrArg Subtype.val hu⟩ ▸ k.2)
      · rintro a ⟨ha, hab⟩
        obtain ⟨k, hk⟩ := (hbdA' a).1 hab
        exact mem_iUnion.2 ⟨⟨k, fun h0 => ha (mem_iUnion.2 ⟨⟨k, h0⟩, hk⟩)⟩, hk⟩)
    (fun x hx => by
      obtain ⟨i, u, -, hu'⟩ := hkey ⟨_, hx⟩ (gB x) rfl
      refine ⟨(hbdB' x).2 ⟨i, (hCτ i).subset ⟨hx, _, hu'⟩⟩, ?_⟩
      exact Filter.mem_of_superset self_mem_nhdsWithin fun a ha =>
        hlevC _ ((hbdB' a).1 ha).choose_spec)
  rcases isEmpty_or_nonempty {i // d i = 0} with hbad | hbad
  · -- no tube is left, so the manifold is Seifert fibred
    have huniv : Y = univ := eq_univ_of_forall fun w => by
      rcases hcov.ge (mem_univ w) with h | h
      · exact Or.inl h
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact Or.inr (mem_iUnion.2 ⟨⟨k, fun h0 => hbad.false ⟨k, h0⟩⟩, hτr k ▸ hk⟩)
    exact ⟨SY.map ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ X))⟩
  · refine (false_of_meridian_fibres htf hthin hYc ?_ SY (fun i : {i // d i = 0} => τ i)
      (fun i => hτ i) (fun i k hik => hτd fun h => hik (Subtype.ext h)) ?_ ?_ ?_ ?_).elim
    · obtain ⟨c₀, hc₀⟩ := hne
      refine isPreconnected_of_forall c₀ fun y hy => ?_
      rcases hy with hy | hy
      · exact ⟨C, subset_union_left, hc₀, hy, hCc⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        refine ⟨C ∪ range (τ i), union_subset_union_right C (subset_iUnion
          (fun i : {i // d i ≠ 0} => range (τ i)) i), Or.inl hc₀, Or.inr hi, ?_⟩
        exact hCc.union (τ i (SolidTorusExtension.circleToDisc 1, 1))
          ((hmeet i _).2 (Circle.norm_coe 1)) (mem_range_self _)
          (isPreconnected_range (τ i).continuous)
    · refine eq_univ_of_forall fun w => ?_
      rcases hcov.ge (mem_univ w) with h | h
      · exact Or.inl (Or.inl h)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        rw [← hτr] at hk
        by_cases h0 : d k = 0
        · exact Or.inr (mem_iUnion.2 ⟨⟨k, h0⟩, hk⟩)
        · exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨k, h0⟩, hk⟩))
    · intro i z
      refine ⟨fun h => ?_, fun h => Or.inl ((hmeet i z).2 h)⟩
      rcases h with h | h
      · exact (hmeet i z).1 h
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact absurd (huniq hk ⟨z, rfl⟩ ▸ i.2) k.2
    · intro c
      rw [CompressibleTorus.boundary_of_collars hN (fun i => heC _) hsideY hfY, mem_preimage,
        mem_iUnion]
      refine exists_congr fun i => ⟨fun h => hlevτ i h, fun h => ?_⟩
      rcases c.2 with hc | hc
      · exact (hCτ i).subset ⟨hc, h⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hc
        exact absurd (huniq hk h ▸ i.2) k.2
    · intro i
      obtain ⟨k, L, hk, hkL⟩ := exists_monomial_of_degree_eq_zero (φ i) i.2
      refine ⟨k, L, hk, fun a b x y hx hy => ?_⟩
      have hxC : (x : X) ∈ C := hx ▸ (hmeet i _).2 (Circle.norm_coe a.1)
      have hyC : (y : X) ∈ C := hy ▸ (hmeet i _).2 (Circle.norm_coe b.1)
      refine (hSA ⟨x, hxC⟩ ⟨y, hyC⟩).trans ?_
      show S.fibres.r ⟨x, hxC⟩ ⟨y, hyC⟩ ↔ _
      rw [show (⟨(x : X), hxC⟩ : C) = bd i (φ i ((φ i).symm a)) from Subtype.ext
          (by rw [Homeomorph.apply_symm_apply]; exact hx),
        show (⟨(y : X), hyC⟩ : C) = bd i (φ i ((φ i).symm b)) from Subtype.ext
          (by rw [Homeomorph.apply_symm_apply]; exact hy),
        hφ, hkL a, hkL b]

end Manifold3.GraphFilling
