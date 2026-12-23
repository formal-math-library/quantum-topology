import Canon.DefectTQFT.AGS.FatGraph
import Canon.Lemmas.DefectTQFT.AGS.CiliumObstruction
import Canon.Lemmas.DefectTQFT.AGS.DoubledLoop
import Canon.Lemmas.DefectTQFT.AGS.HandleWinding
import Canon.Lemmas.DefectTQFT.AGS.HemisphereGraph
import Canon.Lemmas.DefectTQFT.AGS.SmallLoop
import Canon.Lemmas.DefectTQFT.AGS.TorusGraphWinding
import Canon.Lemmas.FurtherTheory.FatGraph.AnnulusExample
import Canon.Lemmas.FurtherTheory.FatGraph.Existence
import Canon.Lemmas.FurtherTheory.FatGraph.ProductLoop
import Canon.Lemmas.FurtherTheory.FatGraph.Puncture
import Canon.Lemmas.FurtherTheory.FatGraph.PuncturedTorusLoop
import Canon.Lemmas.Links3.Topology.CirclePath
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Surface.TorusType
import Canon.Manifold.Orientation.Sanity
import Canon.Lemmas.DefectTQFT.AGS.BandWindow
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Tests for fat graphs on surfaces

* The sphere carries the fat graph without loops, for one of its orientations, and the torus the
  standard one with two loops, for each; a fat graph never preserves orientation and never covers
  its surface.
* The loop of a handle goes down under the first foot and comes back under the second; the cilium
  holds the vertex and the part of the collar over it.
* A small circle at the vertex represents, by the trivial element, its image, and a simple
  polygon through the first band of the torus by the element `a`; what an element represents is
  always a circle, so no point, and no element with contractible image represents one on the circle.
  On a fat graph of the torus `a` represents a circle, but none in the plaquette, and `1` a circle
  on every fat graph.
* With a simple word its inverse is simple, and on every fat graph it represents a circle; with a
  word of a circle the inverse and every conjugate represent it.
* A plaquette may hold one marked point but not two, and on a closed surface the standard pattern
  leaves one closed disc.
* On two annuli `a b` is simple, so represents a circle on every fat graph; on a fat graph of the
  torus `a²` represents none.
* The trivial element and `a` are simple, `a²` is not, nor, on two annuli, is `b a`, whose loop
  would have to cross the cilium; the conjugates of a word of a circle represent it, on the torus
  also its product with the loop around the cilium.
* The plane, a sphere less a marked point, has a fat graph with one loop round it and two
  plaquettes, and there the loop represents a circle.  The loop of every band is simple, and with a
  handle and an annulus the word `l b a` represents a circle.
* The half-edges follow the cilium counterclockwise in the plane of the pattern.
* A fat graph is smooth: the annulus, bent by a homeomorphism of the plane that is only once
  differentiable, is none.
* Every closed oriented surface of genus `g` has a fat graph with the standard pattern: its
  thickening is that surface less a disc.
-/

namespace DefectTQFT.AGS.FatGraphSanity

open scoped Manifold ContDiff
open Set FactorizationHomology

/-- The sphere carries the fat graph without loops. -/
theorem exists_sphere (P : Surface.GluingPattern 0) :
    ∃ (o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (e : C(GluingPattern.Carrier.{0} P, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      IsFatGraphEmbedding o e := by
  obtain ⟨o, e, he, hd, hr, h⟩ := exists_hemisphereEmbedding P
  exact ⟨o, e, FurtherTheory.FatGraph.isFatGraphEmbedding_of_compl he hd hr h⟩

/-- The sphere has a fat graph without loops. -/
theorem nonempty_fatGraph (P : Surface.GluingPattern 0) :
    ∃ o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      Nonempty (FatGraph P o) := by
  obtain ⟨o, e, h⟩ := exists_sphere P
  exact ⟨o, ⟨⟨e, h⟩⟩⟩

/-- A fat graph does not preserve orientation. -/
theorem not_preserves_sphere : ∀ (P : Surface.GluingPattern 0)
    (o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (e : C(GluingPattern.Carrier.{0} P, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
    IsFatGraphEmbedding o e →
    ¬ (Manifold.orientationOfAtlasEq (I := FactorizationHomology.orthantCorners ∅)
        (GluingPattern.atlas_eq_proj.{0} P)
        ((Manifold.Orientation.euclidean 2).toFun 0)).Preserves o e := by
  intro P o e h hp
  have : Nonempty (GluingPattern.Carrier.{0} P) := ⟨basePoint P⟩
  exact Manifold.Orientation.not_preserves_and_reverses _ o e ⟨hp, h.2.2.1⟩

/-- The map of a fat graph on the sphere is an open embedding. -/
theorem isOpenEmbedding_toMap : ∀ (P : Surface.GluingPattern 0)
    (o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (G : FatGraph P o), Topology.IsOpenEmbedding G.toMap :=
  fun _ _ G => G.isFatGraphEmbedding.1

/-- The torus carries the fat graph with the two loops `a`, `b` in either orientation. -/
theorem nonempty_fatGraph_torus (o : Manifold.Orientation (𝓡 2) (Manifold.FlatTorus 2)) :
    Nonempty (FatGraph (standardPattern 1) o) :=
  FurtherTheory.FatGraph.exists_fatGraphEmbedding (S := Manifold.FlatTorus 2)
    (Surface.isOfType_of_homeomorph_standard (S := Manifold.FlatTorus 2)
      (((Homeomorph.piFinTwo fun _ => AddCircle (1 : ℝ)).trans
        ((AddCircle.homeomorphCircle one_ne_zero).prodCongr
          (AddCircle.homeomorphCircle one_ne_zero))).trans Surface.torusHomeomorphStandard)) o

/-- The standard pattern gives the surface of genus `g` less a disc: every closed surface of genus
`g` carries a fat graph with it, in either orientation. -/
theorem nonempty_fatGraph_of_type {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    [T2Space S] : ∀ g : ℕ, Surface.IsOfType S g 0 0 → ∀ o : Manifold.Orientation (𝓡 2) S,
      Nonempty (FatGraph (standardPattern g) o) :=
  fun _ hS o => FurtherTheory.FatGraph.exists_fatGraphEmbedding hS o

section Curves

open Function
open scoped unitInterval

/-- Two injective paths with only the junction in common make an injective path. -/
theorem injective_trans {X : Type*} [TopologicalSpace X] {a b c : X} {p : Path a b} {q : Path b c}
    (hp : Injective p) (hq : Injective q) (h : range p ∩ range q ⊆ {b}) :
    Injective (p.trans q) := by
  intro s t e
  rw [Path.trans_apply, Path.trans_apply] at e
  split_ifs at e with hs ht ht
  · exact Subtype.ext (by have := congrArg Subtype.val (hp e); simp at this; linarith)
  · have hb : p _ = b := h ⟨mem_range_self _, ⟨_, e.symm⟩⟩
    have e1 := congrArg Subtype.val (hp (hb.trans p.target.symm))
    have e2 := congrArg Subtype.val (hq ((e.symm.trans hb).trans q.source.symm))
    simp at e1 e2
    exact Subtype.ext (by linarith)
  · have hb : q _ = b := h ⟨⟨_, e.symm⟩, mem_range_self _⟩
    have e1 := congrArg Subtype.val (hq (hb.trans q.source.symm))
    have e2 := congrArg Subtype.val (hp ((e.symm.trans hb).trans p.target.symm))
    simp at e1 e2
    exact Subtype.ext (by linarith)
  · exact Subtype.ext (by have := congrArg Subtype.val (hq e); simp at this; linarith)

/-- Two injective paths with only their ends in common make a simple closed path. -/
theorem injOn_trans {X : Type*} [TopologicalSpace X] {a b : X} {p : Path a b} {q : Path b a}
    (hp : Injective p) (hq : Injective q) (h : range p ∩ range q ⊆ {a, b}) :
    InjOn (p.trans q) (Ico 0 1) := by
  have key : ∀ s t : I, p s = q t → (s : ℝ) = 1 ∧ (t : ℝ) = 0 ∨ (t : ℝ) = 1 ∧ (s : ℝ) = 0 := by
    intro s t e
    rcases h ⟨mem_range_self s, e ▸ mem_range_self t⟩ with ha | hb
    · exact Or.inr ⟨congrArg Subtype.val (hq ((e.symm.trans ha).trans q.target.symm)),
        congrArg Subtype.val (hp (ha.trans p.source.symm))⟩
    · exact Or.inl ⟨congrArg Subtype.val (hp (hb.trans p.target.symm)),
        congrArg Subtype.val (hq ((e.symm.trans hb).trans q.source.symm))⟩
  intro s hs t ht e
  have hs1 : (s : ℝ) < 1 := hs.2
  have ht1 : (t : ℝ) < 1 := ht.2
  rw [Path.trans_apply, Path.trans_apply] at e
  split_ifs at e with hs' ht' ht'
  · exact Subtype.ext (by have := congrArg Subtype.val (hp e); simp at this; linarith)
  · refine Subtype.ext ?_
    rcases key _ _ e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2 <;> linarith
  · refine Subtype.ext ?_
    rcases key _ _ e.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2 <;> linarith
  · exact Subtype.ext (by have := congrArg Subtype.val (hq e); simp at this; linarith)

/-- A point of the plane. -/
noncomputable abbrev planePt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

/-- The polygon from the vertex through both legs of the first band of the torus, meeting the legs
at the height `h`. -/
noncomputable def polygon (h : ℝ) : Path baseVec baseVec :=
  ((((Path.segment baseVec (planePt (1 / 2) h)).trans
    (Path.segment (planePt (1 / 2) h) (planePt (1 / 2) (-3 / 2)))).trans
    (Path.segment (planePt (1 / 2) (-3 / 2)) (planePt (5 / 2) (-3 / 2)))).trans
    (Path.segment (planePt (5 / 2) (-3 / 2)) (planePt (5 / 2) h))).trans
    (Path.segment (planePt (5 / 2) h) baseVec)

theorem segment_coord (a b : EuclideanSpace ℝ (Fin 2)) (t : I) (j : Fin 2) :
    Path.segment a b t j = a j + (t : ℝ) * (b j - a j) := by
  simp [Path.segment_apply, AffineMap.lineMap_apply_module']
  ring

/-- Lying low enough, the polygon is simple and reaches the line of the cilium at its ends only. -/
theorem polygon_simple :
    InjOn (polygon (1 / 4)) (Ico 0 1) ∧ ∀ t, polygon (1 / 4) t 0 = 0 → t = 0 ∨ t = 1 := by
  let Q (a b : EuclideanSpace ℝ (Fin 2)) := Path.segment a b
  have inj : ∀ a b : EuclideanSpace ℝ (Fin 2), a ≠ b → Injective (Q a b) := fun a b hab s t e => by
    rw [Path.segment_apply, Path.segment_apply] at e
    exact Subtype.ext (AffineMap.lineMap_injective ℝ hab e)
  have mem : ∀ {a b : EuclideanSpace ℝ (Fin 2)} {m}, m ∈ range (Q a b) →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ j, m j = a j + t * (b j - a j) := by
    rintro a b _ ⟨t, rfl⟩
    exact ⟨t, t.2.1, t.2.2, segment_coord a b t⟩
  have ne : ∀ {a b : EuclideanSpace ℝ (Fin 2)}, a 0 ≠ b 0 ∨ a 1 ≠ b 1 → a ≠ b := by
    rintro a b h rfl
    simp at h
  have ext2 : ∀ {a b : EuclideanSpace ℝ (Fin 2)}, a 0 = b 0 → a 1 = b 1 → a = b := fun h0 h1 =>
    PiLp.ext fun j => by fin_cases j <;> assumption
  have i1 := inj baseVec (planePt (1 / 2) (1 / 4)) (ne (Or.inl (by simp [baseVec])))
  have i2 := inj (planePt (1 / 2) (1 / 4)) (planePt (1 / 2) (-3 / 2)) (ne (Or.inr (by norm_num)))
  have i3 := inj (planePt (1 / 2) (-3 / 2)) (planePt (5 / 2) (-3 / 2)) (ne (Or.inl (by norm_num)))
  have i4 := inj (planePt (5 / 2) (-3 / 2)) (planePt (5 / 2) (1 / 4)) (ne (Or.inr (by norm_num)))
  have i5 := inj (planePt (5 / 2) (1 / 4)) baseVec (ne (Or.inl (by simp [baseVec])))
  have hI : InjOn (polygon (1 / 4)) (Ico 0 1) := by
    refine injOn_trans
      (injective_trans (injective_trans (injective_trans i1 i2 ?_) i3 ?_) i4 ?_) i5 ?_ <;>
      rintro m ⟨h1, h2⟩ <;> simp only [Path.trans_range, Set.mem_union] at h1 <;>
      obtain ⟨u, hu0, hu1, hu⟩ := mem h2 <;>
      have f0 := hu 0 <;> have f1 := hu 1 <;> simp [baseVec] at f0 f1
    · obtain ⟨s, hs0, hs1, hs⟩ := mem h1
      have e0 := hs 0
      have e1 := hs 1
      simp [baseVec] at e0 e1
      refine ext2 ?_ ?_ <;> simp <;> nlinarith
    · rcases h1 with h | h <;> obtain ⟨s, hs0, hs1, hs⟩ := mem h <;>
        have e0 := hs 0 <;> have e1 := hs 1 <;> simp [baseVec] at e0 e1 <;>
        refine ext2 ?_ ?_ <;> simp <;> nlinarith
    · rcases h1 with (h | h) | h <;> obtain ⟨s, hs0, hs1, hs⟩ := mem h <;>
        have e0 := hs 0 <;> have e1 := hs 1 <;> simp [baseVec] at e0 e1 <;>
        refine ext2 ?_ ?_ <;> simp <;> nlinarith
    · rcases h1 with ((h | h) | h) | h <;> obtain ⟨s, hs0, hs1, hs⟩ := mem h <;>
        have e0 := hs 0 <;> have e1 := hs 1 <;> simp [baseVec] at e0 e1
      · exact Or.inl (ext2 (by simp [baseVec]; nlinarith) (by simp [baseVec]; nlinarith))
      · exfalso; nlinarith
      · exfalso; nlinarith
      · exact Or.inr (ext2 (by simp; nlinarith) (by simp; nlinarith))
  refine ⟨hI, fun t ht => ?_⟩
  have hb : polygon (1 / 4) t = baseVec := by
    have hm : polygon (1 / 4) t ∈ range (polygon (1 / 4)) := mem_range_self t
    generalize polygon (1 / 4) t = m at ht hm ⊢
    simp only [polygon, Path.trans_range, Set.mem_union] at hm
    rcases hm with (((h | h) | h) | h) | h <;> obtain ⟨s, hs0, hs1, hs⟩ := mem h <;>
      have e0 := hs 0 <;> have e1 := hs 1 <;> simp [baseVec] at e0 e1 <;>
      refine ext2 ?_ ?_ <;> simp [baseVec] <;> nlinarith
  by_contra hne
  rw [not_or] at hne
  exact hne.1 (hI ⟨t.2.1, lt_of_le_of_ne t.2.2 hne.2⟩ ⟨le_rfl, zero_lt_one⟩
    (hb.trans (polygon (1 / 4)).source.symm))

/-- The handle loop of `a` is simple and is the curve word of a simple loop in the surface of the
torus. -/
theorem exists_isCurveWordAlong_handle :
    IsSimpleLoopWord (standardPattern 1) (FreeGroup.of (0 : Fin (2 * 1))) ∧ ∃ c, c.Nontrivial ∧
      IsCurveWordAlong (ContinuousMap.id (GluingPattern.Carrier.{0} (standardPattern 1))) c
        (FreeGroup.of (0 : Fin (2 * 1))) := by
  obtain ⟨⟨ha, hb⟩, -⟩ := toEquiv_standardPattern_one
  let A : Set (EuclideanSpace ℝ (Fin 2)) := sheetSet (standardPattern 1) (0 : Fin (2 * 1))
  have hstrip : ∀ {v : EuclideanSpace ℝ (Fin 2)}, 0 < v 1 → v 1 < 1 → v ∈ A := fun h h' =>
    Or.inl ⟨h, h'⟩
  have hL : ∀ {v : EuclideanSpace ℝ (Fin 2)}, v 0 = 1 / 2 → -2 < v 1 → v 1 < 1 → v ∈ A :=
    fun h h' h'' => Or.inr ⟨h', Or.inl ⟨h'', Or.inl (by rw [h, ha]; norm_num)⟩⟩
  have hR : ∀ {v : EuclideanSpace ℝ (Fin 2)}, v 0 = 5 / 2 → -2 < v 1 → v 1 < 1 → v ∈ A :=
    fun h h' h'' => Or.inr ⟨h', Or.inl ⟨h'', Or.inr (by rw [h, hb]; norm_num)⟩⟩
  have hB : ∀ {v : EuclideanSpace ℝ (Fin 2)}, v 1 = -3 / 2 → 1 / 4 < v 0 → v 0 < 11 / 4 → v ∈ A :=
    fun h h' h'' => Or.inr ⟨by rw [h]; norm_num, Or.inr ⟨by rw [h]; norm_num,
      by rw [ha, hb]; norm_num; constructor <;> linarith⟩⟩
  have hmem : ∀ h : ℝ, 0 < h → h < 1 → ∀ t, polygon h t ∈ A := by
    intro h h0 h1 t
    have ht : polygon h t ∈ range (polygon h) := mem_range_self t
    generalize polygon h t = v at ht ⊢
    simp only [polygon, Path.trans_range, Set.mem_union] at ht
    rcases ht with (((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩) | ⟨u, rfl⟩) | ⟨u, rfl⟩ <;>
      obtain ⟨u0, u1⟩ := u.2
    · refine hstrip ?_ ?_ <;> rw [segment_coord] <;> simp [baseVec] <;> nlinarith
    · refine hL ?_ ?_ ?_ <;> rw [segment_coord] <;> simp <;> nlinarith
    · refine hB ?_ ?_ ?_ <;> rw [segment_coord] <;> simp <;> nlinarith
    · refine hR ?_ ?_ ?_ <;> rw [segment_coord] <;> simp <;> nlinarith
    · refine hstrip ?_ ?_ <;> rw [segment_coord] <;> simp [baseVec] <;> nlinarith
  have hbase : baseVec ∈ A := hstrip (by simp [baseVec]) (by norm_num [baseVec])
  have haff : ∀ (s : ℝ) (t : I), (1 - s) • polygon (1 / 4) t + s • polygon (1 / 2) t =
      polygon ((1 - s) * (1 / 4) + s * (1 / 2)) t := by
    intro s t
    simp only [polygon, Path.trans_apply]
    split_ifs <;> ext j <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, segment_coord] <;>
      fin_cases j <;> simp [baseVec] <;> ring
  have hsheet : ∀ (v : A), (v : EuclideanSpace ℝ (Fin 2)) = baseVec →
      sheet (standardPattern 1) (0 : Fin (2 * 1)) v = basePoint (standardPattern 1) :=
    fun v hv => by
    refine ULift.ext _ _ (Subtype.ext (Prod.ext hv ?_))
    show _ * min ((v : EuclideanSpace ℝ (Fin 2)) 1) 0 = (0 : ℝ)
    rw [hv]
    norm_num [baseVec]
  have hpl : ∀ t, planeLoop (standardPattern 1) (0 : Fin (2 * 1)) t = polygon (1 / 2) t := by
    intro t
    unfold planeLoop polygon footVec planePt
    simp only [Path.trans_apply]
    rw [ha, hb]
    norm_num
  let γ : Path (basePoint (standardPattern 1)) (basePoint (standardPattern 1)) :=
    { toFun := fun t => sheet (standardPattern 1) (0 : Fin (2 * 1))
        ⟨polygon (1 / 4) t, hmem _ (by norm_num) (by norm_num) t⟩
      continuous_toFun :=
        (sheet _ _).continuous.comp ((polygon (1 / 4)).continuous.subtype_mk _)
      source' := hsheet _ (polygon (1 / 4)).source
      target' := hsheet _ (polygon (1 / 4)).target }
  obtain ⟨hi, hc⟩ := polygon_simple
  have hq : ∀ t, (γ t).down.1.1 = polygon (1 / 4) t := fun t => rfl
  have hinj : InjOn γ (Ico 0 1) := fun s hs t ht e =>
    hi hs ht (by rw [← hq s, ← hq t, e])
  suffices hmk : FundamentalGroup.Concat.mk γ =
      graphClassHom (standardPattern 1) (FreeGroup.of (0 : Fin (2 * 1))) by
    refine ⟨⟨γ, hmk, hinj, fun t ht => hc t ?_⟩, range γ, ?_, γ, basePoint _, γ, Path.refl _, hmk,
      hinj, rfl, ⟨((Path.Homotopy.reflTrans _).symm).trans (Path.Homotopy.transRefl _).symm⟩⟩
    · have h := ht.2
      rwa [hq] at h
    refine ⟨_, ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩, _, ⟨0, rfl⟩, fun h => ?_⟩
    have h' := hinj ⟨show (0 : ℝ) ≤ 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
      ⟨le_refl _, show (0 : ℝ) < 1 by norm_num⟩ h
    exact absurd (congrArg Subtype.val h') (by norm_num)
  rw [graphClassHom, FreeGroup.lift_apply_of]
  unfold FundamentalGroup.Concat.mk
  refine congrArg MulOpposite.op
    (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_))
  refine ⟨⟨⟨⟨fun q : I × I => sheet (standardPattern 1) (0 : Fin (2 * 1))
      ⟨(1 - (q.1 : ℝ)) • polygon (1 / 4) q.2 + (q.1 : ℝ) • polygon (1 / 2) q.2,
        (haff q.1 q.2) ▸
          hmem _ (by nlinarith [q.1.2.1, q.1.2.2]) (by nlinarith [q.1.2.1, q.1.2.2]) _⟩,
      (sheet _ _).continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩,
      fun t => ?_, fun t => ?_⟩, ?_⟩⟩
  · exact congrArg (sheet _ _) (Subtype.ext (by simp))
  · exact congrArg (sheet _ _) (Subtype.ext (by simp [hpl t]))
  · rintro r x hx
    refine congrArg (sheet _ _) (Subtype.ext ?_)
    rcases hx with rfl | rfl <;> simp [← add_smul]

/-- The square of `a` is not simple: on a fat graph of the torus the loop would have turns twice
those of `a`, which are not zero, and so pass twice through some point. -/
theorem not_isSimpleLoopWord_sq :
    ¬ IsSimpleLoopWord (standardPattern 1)
      (FreeGroup.of (0 : Fin (2 * 1)) * FreeGroup.of 0) := by
  rintro ⟨γ, hγ, hinj, -⟩
  obtain ⟨e⟩ := nonempty_fatGraph_torus (Manifold.FlatTorus.orientation 2)
  let x := e.toMap (basePoint (standardPattern 1))
  let Φ := (FundamentalGroup.Concat.map e.toMap rfl).comp (graphClassHom (standardPattern 1))
  let u : Fin 2 → ℤ := fun i =>
    Multiplicative.toAdd (turnsHom x i (Φ (FreeGroup.of (0 : Fin (2 * 1)))))
  refine not_injOn_of_turns_double (γ.map e.toMap.continuous) (u := u) (fun hu => ?_) (fun i => ?_)
    fun s hs t ht h => hinj hs ht (e.isFatGraphEmbedding.1.injective h)
  · obtain ⟨v, -, hv, -⟩ := exists_crossing_maps e.isFatGraphEmbedding.1
    have h1 : Φ (FreeGroup.of (0 : Fin (2 * 1))) = 1 := injective_turnsHom x (funext fun i => by
      show turnsHom x i _ = turnsHom x i 1
      rw [map_one]
      exact Multiplicative.toAdd.injective ((congrFun hu i).trans toAdd_one.symm))
    refine hv ?_
    change FundamentalGroup.Concat.map v rfl (Φ (FreeGroup.of 0)) = 1
    rw [h1, map_one]
  · have h2 : FundamentalGroup.Concat.mk (γ.map e.toMap.continuous) =
        Φ (FreeGroup.of (0 : Fin (2 * 1)) * FreeGroup.of 0) := by
      show _ = FundamentalGroup.Concat.map e.toMap rfl (graphClassHom _ _)
      rw [← hγ, map_concat_mk]
    rw [h2, map_mul, map_mul]
    exact (congrArg₂ (· * ·) (ofAdd_toAdd _).symm (ofAdd_toAdd _).symm).trans (ofAdd_add _ _).symm

/-- On two annuli, one after the other, `b a` is not simple from the boundary: a simple loop of
this class passes between the vertex and the marked interval. -/
theorem not_isSimpleLoopWord_annuli :
    ¬ IsSimpleLoopWord (standardPattern 0 2)
      (FreeGroup.of (1 : Fin (2 * 0 + 2)) * FreeGroup.of 0) :=
  _root_.DefectTQFT.AGS.not_isSimpleLoopWord_annuli

/-- A contractible loop of the circle is not simple. -/
theorem not_injOn_of_nullhomotopic {x : Circle} (δ : Path x x)
    (h : δ.Homotopic (Path.refl x)) : ¬ InjOn δ (Ico 0 1) := fun hinj => by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective x
  let L : C(I, ℝ) := Circle.isCoveringMap_exp.liftPath δ.toContinuousMap θ (by simp)
  have hL : ∀ t, Circle.exp (L t) = δ t := fun t =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts δ.toContinuousMap θ (by simp)) t
  have hL0 : L 0 = θ := Circle.isCoveringMap_exp.liftPath_zero δ.toContinuousMap θ (by simp)
  have hL1 : L 1 = θ := by
    refine (Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
      (γ₀ := δ.toContinuousMap) (γ₁ := (Path.refl (Circle.exp θ)).toContinuousMap) h θ (by simp)
      (by simp)).trans ?_
    have hc : ContinuousMap.const _ θ = Circle.isCoveringMap_exp.liftPath
        (Path.refl (Circle.exp θ)).toContinuousMap θ (by simp) :=
      (Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext fun t => rfl, rfl⟩
    rw [← hc]
    rfl
  have key : ∀ s t : I, (s : ℝ) < 1 → (t : ℝ) < 1 → L s = L t → s = t := fun s t hs ht e =>
    hinj ⟨s.2.1, hs⟩ ⟨t.2.1, ht⟩ (by rw [← hL, ← hL, e])
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let a : ℝ → ℝ := fun r => L (projIcc 0 1 zero_le_one r)
  have ha : Continuous a := L.continuous.comp continuous_projIcc
  have h0 : a 0 = θ := by simp [a, hL0]
  have h1 : a 1 = θ := by simp [a, hL1]
  have hne : a (1 / 2) ≠ θ := fun e => by
    have := congrArg Subtype.val (key m 0 (by norm_num [m]) (by norm_num)
      (by rw [hL0]; rwa [show a (1 / 2) = L m from congrArg L (projIcc_of_mem _ m.2)] at e))
    norm_num [m] at this
  obtain ⟨r, hr, er⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1 / 2) ha.continuousOn
    (show (θ + a (1 / 2)) / 2 ∈ uIcc (a 0) (a (1 / 2)) by
      rw [h0, mem_uIcc]; rcases le_total θ (a (1 / 2)) with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith)
  obtain ⟨r', hr', er'⟩ := intermediate_value_uIcc (a := (1 / 2 : ℝ)) (b := 1) ha.continuousOn
    (show (θ + a (1 / 2)) / 2 ∈ uIcc (a (1 / 2)) (a 1) by
      rw [h1, mem_uIcc]; rcases le_total θ (a (1 / 2)) with h | h
      · right; constructor <;> linarith
      · left; constructor <;> linarith)
  rw [uIcc_of_le (by norm_num)] at hr hr'
  have hr1 : r' < 1 := lt_of_le_of_ne hr'.2 fun e => by
    rw [e, h1] at er'
    exact hne (by linarith)
  have hr0 : r < 1 / 2 := lt_of_le_of_ne hr.2 fun e => by
    rw [e] at er
    exact hne (by linarith)
  have hI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, by linarith⟩
  have hI' : r' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr'.1], hr'.2⟩
  have := congrArg Subtype.val (key ⟨r, hI⟩ ⟨r', hI'⟩ (show r < 1 by linarith) hr1
    (by have e := er.trans er'.symm; simpa [a, projIcc_of_mem _ hI, projIcc_of_mem _ hI'] using e))
  simp at this
  linarith [hr'.1]

/-- Along `bandMap` an element with contractible image, such as the loop `b`, represents no curve
of the circle. -/
theorem not_isCurveWordAlong_bandMap (c : Set Circle) :
    ¬ IsCurveWordAlong bandMap c (FreeGroup.of (1 : Fin (2 * 1))) := by
  rintro ⟨γ, x, δ, β, hγ, hδ, -, hh⟩
  refine not_injOn_of_nullhomotopic δ ?_ hδ
  have hn : (γ.map bandMap.continuous).Homotopic (Path.refl _) := by
    have h := congrArg MulOpposite.unop
      ((congrArg (FundamentalGroup.Concat.map bandMap rfl) hγ).trans bandMap_loops.2)
    change FundamentalGroup.mapOfEq bandMap rfl (FundamentalGroup.fromPath _) = 1 at h
    rw [FundamentalGroup.mapOfEq_apply] at h
    exact Path.Homotopic.Quotient.eq.1 h
  refine Path.Homotopic.Quotient.eq.1 ?_
  have e := (Path.Homotopic.Quotient.eq.2 hn).symm.trans (Path.Homotopic.Quotient.eq.2 hh)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at e ⊢
  calc Path.Homotopic.Quotient.mk δ
      = (Path.Homotopic.Quotient.mk β).symm.trans
          ((((Path.Homotopic.Quotient.mk β).trans (Path.Homotopic.Quotient.mk δ)).trans
            (Path.Homotopic.Quotient.mk β).symm).trans (Path.Homotopic.Quotient.mk β)) := by
        simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
        rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans]
    _ = _ := by rw [← e, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans]

end Curves

variable {n : ℕ} {P : Surface.GluingPattern n} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]

/-- A fat graph is not the whole surface: no puncture is an end of the thickened graph. -/
theorem not_surjective {o : Manifold.Orientation (𝓡 2) S}
    {e : C(GluingPattern.Carrier.{0} P, S)} (h : IsFatGraphEmbedding o e) :
    ¬ Function.Surjective e := fun hs => by
  have hK : IsCompact (univ : Set (GluingPattern.Carrier.{0} P)) := by
    have := h.2.2.2.1
    rw [hs.range_eq, closure_univ] at this
    rwa [h.1.isInducing.isCompact_iff, image_univ, hs.range_eq]
  have hc : Continuous fun m : GluingPattern.Carrier.{0} P => m.down.1.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp
      (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))
  obtain ⟨b, hb⟩ := (hK.image hc).bddAbove
  have : b + 1 ≤ b := hb ⟨ULift.up ⟨((!₂[b + 1, 1 / 2] : EuclideanSpace ℝ (Fin 2)), 0),
    Or.inl ⟨by norm_num, by norm_num, rfl⟩⟩, mem_univ _, by simp⟩
  linarith

/-- The map of a fat graph is no surjection. -/
theorem fatGraph_not_surjective [T2Space S] {o : Manifold.Orientation (𝓡 2) S}
    (G : FatGraph P o) :
    ¬ Function.Surjective G.toMap :=
  not_surjective G.isFatGraphEmbedding

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] in
/-- The loop of a handle is at the bottom of its first leg at time `1/8` and at the bottom of its
second at time `1/4`. -/
theorem planeLoop_feet : ∀ (P : Surface.GluingPattern 2) (i : Fin 2),
    (planeLoop P i).extend (1 / 8) = footVec (P.toEquiv (.inl i)) (-3 / 2) ∧
      (planeLoop P i).extend (1 / 4) = footVec (P.toEquiv (.inr i)) (-3 / 2) := by
  intro P i
  unfold planeLoop
  constructor
  · rw [Path.extend_trans_of_le_half _ _ (by norm_num),
      Path.extend_trans_of_le_half _ _ (by norm_num),
      Path.extend_trans_of_le_half _ _ (by norm_num),
      Path.extend_trans_of_half_le _ _ (by norm_num)]
    norm_num
  · rw [Path.extend_trans_of_le_half _ _ (by norm_num),
      Path.extend_trans_of_le_half _ _ (by norm_num),
      Path.extend_trans_of_half_le _ _ (by norm_num)]
    norm_num

/-- The collar of the marked interval over the vertex lies in the cilium, and so does the
vertex. -/
theorem collar_mem_cilium : ∀ (P : Surface.GluingPattern 0) (t : ℝ),
    GluingPattern.collar.{0} P (ModelDisk.ofPlane !₂[t, 0]) ∈ cilium P ∧
      basePoint P ∈ cilium P := by
  intro P t
  refine ⟨⟨(GluingPattern.half_lt_collarHeight t).le, ?_⟩,
    ⟨by norm_num [basePoint, baseVec], by simp [basePoint, baseVec]⟩⟩
  show -((!₂[t, 0] : EuclideanSpace ℝ (Fin 2)) 1) = 0
  simp

/-- Away from the vertex the cilium lies in the collar of the marked interval. -/
theorem cilium_subset_collar : ∀ (P : Surface.GluingPattern 0) (m : GluingPattern.Carrier.{0} P),
    m ∈ cilium P → m = basePoint P ∨ m ∈ range (GluingPattern.collar.{0} P) := by
  intro P m hm
  obtain ⟨h1, h2, hz⟩ : 0 < m.down.1.1 1 ∧ m.down.1.1 1 < 1 ∧ m.down.1.2 = 0 :=
    m.down.2.resolve_right fun ⟨i, _⟩ => i.elim0
  rcases eq_or_lt_of_le hm.1 with h | h
  · refine Or.inl (ULift.ext _ _ (Subtype.ext (Prod.ext (PiLp.ext fun i => ?_) hz)))
    fin_cases i
    · simpa [basePoint, baseVec] using hm.2
    · simpa [basePoint, baseVec] using h.symm
  · obtain ⟨y, hy⟩ : 2 * m.down.1.1 1 - 1 ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      constructor <;> linarith
    refine Or.inr ⟨ModelDisk.ofPlane !₂[y, 0],
      ULift.ext _ _ (Subtype.ext (Prod.ext (PiLp.ext fun i => ?_) hz.symm))⟩
    fin_cases i
    · show -((!₂[y, 0] : EuclideanSpace ℝ (Fin 2)) 1) = m.down.1.1 0
      simp [hm.2]
    · show GluingPattern.collarHeight ((!₂[y, 0] : EuclideanSpace ℝ (Fin 2)) 0) = m.down.1.1 1
      simp [GluingPattern.collarHeight, hy]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] in
/-- On an embedded graph a small circle at the vertex is a curve of the trivial element. -/
theorem exists_isCurveWordAlong_one (e : C(GluingPattern.Carrier.{0} P, S))
    (he : Function.Injective e) :
    IsSimpleLoopWord P 1 ∧ ∃ c, c.Nontrivial ∧ IsCurveWordAlong e c 1 := by
  obtain ⟨γ, hinj, hx, hnull⟩ := exists_smallLoop P (basePoint P) rfl
  have hmk : FundamentalGroup.Concat.mk γ = graphClassHom P 1 := by
    rw [map_one, FundamentalGroup.Concat.one_eq_mk_refl]
    unfold FundamentalGroup.Concat.mk
    rw [Path.Homotopic.Quotient.eq.2 hnull]
  refine ⟨⟨γ, hmk, hinj, fun t ht => hx t ht.2⟩, range (γ.map e.continuous), ?_,
    γ, e (basePoint P), γ.map e.continuous, Path.refl _, hmk, ?_, rfl, ?_⟩
  · refine ⟨_, ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩, _, ⟨0, rfl⟩, fun h => ?_⟩
    have h' := hinj ⟨show (0 : ℝ) ≤ 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
      ⟨le_refl _, show (0 : ℝ) < 1 by norm_num⟩ (he h)
    exact absurd (congrArg Subtype.val h') (by norm_num)
  · exact fun a ha b hb h => hinj ha hb (he h)
  · exact ⟨((Path.Homotopy.reflTrans _).symm).trans (Path.Homotopy.transRefl _).symm⟩

/-- A point is not a curve. -/
theorem not_isCurveWordAlong_singleton : ∀ (P : Surface.GluingPattern 0)
    (e : C(GluingPattern.Carrier.{0} P, GluingPattern.Carrier.{0} P)) (x : GluingPattern.Carrier P),
    ¬ IsCurveWordAlong e {x} 1 := by
  rintro P e x ⟨γ, y, δ, β, -, hδ, hc, -⟩
  have hx : ∀ t, δ t = x := fun t => (hc ▸ mem_range_self t : δ t ∈ ({x} : Set _))
  have h' := hδ ⟨show (0 : ℝ) ≤ 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    ⟨le_refl _, show (0 : ℝ) < 1 by norm_num⟩
    ((hx ⟨1 / 2, by norm_num, by norm_num⟩).trans (hx 0).symm)
  exact absurd (congrArg Subtype.val h') (by norm_num)

section Notion

open FundamentalGroup (Concat)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] in
/-- An embedding carries the curves of the thickened graph to curves of the surface. -/
theorem isCurveWordAlong_image {e : C(GluingPattern.Carrier.{0} P, S)}
    (he : Function.Injective e) {c : Set (GluingPattern.Carrier.{0} P)} {w : FreeGroup (Fin n)}
    (h : IsCurveWordAlong (ContinuousMap.id _) c w) : IsCurveWordAlong e (e '' c) w := by
  obtain ⟨γ, x, δ, β, hγ, hδ, hr, hh⟩ := h
  refine ⟨γ, e x, δ.map e.continuous, β.map e.continuous, hγ,
    fun a ha b hb hab => hδ ha hb (he hab), ?_, ?_⟩
  · rw [← hr, ← range_comp]
    rfl
  · have h' := hh.map e
    simp only [Path.map_trans] at h'
    exact h'

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] in
/-- A conjugate of a word of a circle is a word of the circle. -/
theorem isCurveWordAlong_conj {e : C(GluingPattern.Carrier.{0} P, S)} {c : Set S}
    {w : FreeGroup (Fin n)} (h : IsCurveWordAlong e c w) (v : FreeGroup (Fin n)) :
    IsCurveWordAlong e c (v * w * v⁻¹) := by
  obtain ⟨γ, x, δ, β, hγ, hδ, hr, hh⟩ := h
  obtain ⟨ν, hν⟩ : ∃ ν : Path (basePoint P) (basePoint P), Concat.mk ν = graphClassHom P v :=
    ⟨Quotient.out (FundamentalGroup.toPath (graphClassHom P v).unop),
      congrArg MulOpposite.op (Quotient.out_eq _)⟩
  refine ⟨ν.trans (γ.trans ν.symm), x, δ, (ν.map e.continuous).trans β, ?_, hδ, hr, ?_⟩
  · rw [map_mul, map_mul, map_inv, ← hν, ← hγ, Concat.inv_mk, Concat.mk_mul_mk, Concat.mk_mul_mk]
    refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  · have hh' := Path.Homotopic.Quotient.eq.2 hh
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [Path.map_trans, Path.map_trans, Path.trans_symm, Path.map_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc] at hh' ⊢
    rw [hh']
    simp only [Path.Homotopic.Quotient.trans_assoc]

/-- On a fat graph of the torus the element `a` represents a circle, and on every fat graph the
trivial element does. -/
theorem exists_isCurveWord :
    (∀ (o : Manifold.Orientation (𝓡 2) (Manifold.FlatTorus 2))
      (e : FatGraph (standardPattern 1) o),
        ∃ c, c.Nontrivial ∧ IsCurveWord e c (FreeGroup.of 0)) ∧
    ∀ [T2Space S] (o : Manifold.Orientation (𝓡 2) S) (e : FatGraph P o),
      ∃ c, c.Nontrivial ∧ IsCurveWord e c 1 := by
  refine ⟨fun o e => ?_, fun o e =>
    (exists_isCurveWordAlong_one e.toMap e.isFatGraphEmbedding.1.injective).2⟩
  obtain ⟨-, c, hn, hc⟩ := exists_isCurveWordAlong_handle
  exact ⟨e.toMap '' c, hn.image e.isFatGraphEmbedding.1.injective,
    isCurveWordAlong_image e.isFatGraphEmbedding.1.injective hc⟩

/-- A circle in the plaquette of a fat graph of the torus is not represented by `a`: it is
contractible and `a` is not. -/
theorem not_isCurveWord_plaquette : ∀ (o : Manifold.Orientation (𝓡 2) (Manifold.FlatTorus 2))
    (e : FatGraph (standardPattern 1) o) (c : Set (Manifold.FlatTorus 2)),
    c ⊆ (range e.toMap)ᶜ → ¬ IsCurveWord e c (FreeGroup.of 0) := by
  rintro o e c hc ⟨γ, x, δ, β, hγ, -, hr, hh⟩
  have : PreconnectedSpace (Manifold.FlatTorus 2) :=
    (inferInstanceAs (PreconnectedSpace (Fin 2 → AddCircle (1 : ℝ))))
  obtain ⟨φ⟩ := FurtherTheory.FatGraph.nonempty_compl_homeomorph one_pos e.isFatGraphEmbedding
  have hcv := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
    (Metric.nonempty_closedBall.2 zero_le_one)
  have := φ.contractibleSpace
  have hmem : ∀ t, δ t ∈ (range e.toMap)ᶜ := fun t => hc (hr ▸ mem_range_self t)
  let δ' : Path (⟨x, δ.source ▸ hmem 0⟩ : ↥(range e.toMap)ᶜ) ⟨x, δ.source ▸ hmem 0⟩ :=
    ⟨⟨fun t => ⟨δ t, hmem t⟩, by fun_prop⟩, Subtype.ext δ.source, Subtype.ext δ.target⟩
  have hnull : δ.Homotopic (Path.refl x) :=
    (SimplyConnectedSpace.paths_homotopic δ' (Path.refl _)).map
      ⟨Subtype.val, continuous_subtype_val⟩
  let Φ := (Concat.map e.toMap rfl).comp (graphClassHom (standardPattern 1))
  have hk : FreeGroup.of (0 : Fin (2 * 1)) ∈ Φ.ker := by
    have hq : (γ.map e.toMap.continuous).Homotopic (Path.refl _) :=
      hh.trans ((((Path.Homotopic.refl β).hcomp hnull).hcomp (Path.Homotopic.refl β.symm)).trans
        ((((Path.Homotopy.transRefl β).hcomp (Path.Homotopy.refl β.symm)).trans
          (Path.Homotopy.reflTransSymm β).symm) |> Nonempty.intro))
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← hγ]
    refine MulOpposite.unop_injective ?_
    show FundamentalGroup.mapOfEq e.toMap rfl (FundamentalGroup.fromPath _) = 1
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.eq.2 hq
  obtain ⟨v, -, hv, -⟩ := exists_crossing_maps e.isFatGraphEmbedding.1
  refine hv ?_
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at hk
  rw [hk, map_one]

/-- On the torus the surface decides, not the thickened graph: a word times the loop around the
cilium represents the same circles. -/
theorem isCurveWord_mul_boundary : ∀ (o : Manifold.Orientation (𝓡 2) (Manifold.FlatTorus 2))
    (e : FatGraph (standardPattern 1) o) (c : Set (Manifold.FlatTorus 2))
    (w : FreeGroup (Fin (2 * 1))), IsCurveWord e c w → IsCurveWord e c (w * boundaryWord 1) := by
  rintro o e c w ⟨γ, x, δ, β, hγ, hδ, hr, hh⟩
  obtain ⟨γ', hγ'⟩ : ∃ γ' : Path (basePoint (standardPattern 1)) (basePoint (standardPattern 1)),
      Concat.mk γ' = graphClassHom (standardPattern 1) (w * boundaryWord 1) :=
    ⟨Quotient.out (FundamentalGroup.toPath (graphClassHom _ (w * boundaryWord 1)).unop),
      congrArg MulOpposite.op (Quotient.out_eq _)⟩
  let Φ := (Concat.map e.toMap rfl).comp (graphClassHom (standardPattern 1))
  have hk : Φ (boundaryWord 1) = 1 := by
    refine injective_turnsHom _ (funext fun i => ?_)
    have h : ∀ ψ : FreeGroup (Fin (2 * 1)) →* Multiplicative ℤ, ψ (boundaryWord 1) = 1 := fun ψ => by
      simp [boundaryWord, List.finRange_succ, mul_comm, mul_assoc]
    exact (h ((turnsHom _ i).comp Φ)).trans (map_one _).symm
  have hq : Φ (w * boundaryWord 1) = Φ w := (map_mul Φ _ _).trans
    ((congrArg (Φ w * ·) hk).trans (_root_.mul_one (Φ w)))
  simp only [Φ, MonoidHom.comp_apply, ← hγ, ← hγ', map_concat_mk] at hq
  exact ⟨γ', x, δ, β, hγ', hδ, hr, Path.Homotopic.trans
    (Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath
      (MulOpposite.op_injective hq))) hh⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] in
/-- A loop of the inverse class: the reversed loop. -/
theorem concatMk_symm {γ : Path (basePoint P) (basePoint P)} {w : FreeGroup (Fin n)}
    (h : Concat.mk γ = graphClassHom P w) : Concat.mk γ.symm = graphClassHom P w⁻¹ := by
  rw [map_inv, ← h, Concat.inv_mk]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] in
/-- A simple loop run backwards is simple: the reversal of a parametrisation that is injective
but for its ends is one again. -/
theorem injOn_symm {X : Type*} [TopologicalSpace X] {x : X} {δ : Path x x}
    (h : InjOn δ (Ico 0 1)) : InjOn δ.symm (Ico 0 1) := by
  intro a ha b hb hab
  simp only [Path.symm_apply, Function.comp_apply] at hab
  have key : ∀ c : unitInterval, c < 1 → δ (unitInterval.symm c) =
      δ (if c = 0 then 0 else unitInterval.symm c) := by
    intro c _
    split_ifs with h0
    · rw [h0, unitInterval.symm_zero, δ.target, δ.source]
    · rfl
  have mem : ∀ c : unitInterval,
      (if c = 0 then 0 else unitInterval.symm c) ∈ Ico (0 : unitInterval) 1 := by
    intro c
    split_ifs with h0
    · exact ⟨le_rfl, zero_lt_one⟩
    · refine ⟨(unitInterval.symm c).2.1, lt_of_le_of_ne (unitInterval.symm c).2.2 fun e => h0 ?_⟩
      rw [← unitInterval.symm_symm c]
      exact (congrArg unitInterval.symm e).trans unitInterval.symm_one
  rw [key a ha.2, key b hb.2] at hab
  have e := h (mem a) (mem b) hab
  split_ifs at e with h1 h2 h2
  · exact h1.trans h2.symm
  · exact absurd ((congrArg unitInterval.symm e).symm.trans unitInterval.symm_zero)
      (by rw [unitInterval.symm_symm]; exact hb.2.ne)
  · exact absurd ((congrArg unitInterval.symm e).trans unitInterval.symm_zero)
      (by rw [unitInterval.symm_symm]; exact ha.2.ne)
  · rw [← unitInterval.symm_symm a, e, unitInterval.symm_symm]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] in
/-- With a word its inverse is simple: neither direction of the loop is preferred at the
cilium. -/
theorem isSimpleLoopWord_inv {w : FreeGroup (Fin n)} (h : IsSimpleLoopWord P w) :
    IsSimpleLoopWord P w⁻¹ := by
  obtain ⟨γ, hγ, hinj, hc⟩ := h
  refine ⟨γ.symm, concatMk_symm hγ, injOn_symm hinj, fun t ht => ?_⟩
  rcases hc _ ht with h0 | h1
  · refine Or.inr ?_
    rw [← unitInterval.symm_symm t, h0, unitInterval.symm_zero]
  · refine Or.inl ?_
    rw [← unitInterval.symm_symm t, h1, unitInterval.symm_one]

/-- A simple loop word gives a circle: on every fat graph it represents the image of its loop,
which has more than one point. -/
theorem isCurveWord_of_isSimpleLoopWord [T2Space S]
    {o : Manifold.Orientation (𝓡 2) S} (e : FatGraph P o)
    {w : FreeGroup (Fin n)} (h : IsSimpleLoopWord P w) :
    ∃ c : Set S, c.Nontrivial ∧ IsCurveWord e c w := by
  obtain ⟨γ, hγ, hinj, -⟩ := h
  have he := e.isFatGraphEmbedding.1.injective
  refine ⟨range (γ.map e.toMap.continuous), ?_, γ, _, γ.map e.toMap.continuous, Path.refl _, hγ,
    fun a ha b hb hab => hinj ha hb (he hab), rfl,
    ⟨((Path.Homotopy.reflTrans _).symm).trans (Path.Homotopy.transRefl _).symm⟩⟩
  refine ⟨_, mem_range_self ⟨1 / 2, by norm_num, by norm_num⟩, _, mem_range_self 0, fun h' => ?_⟩
  have h2 := hinj ⟨show (0 : ℝ) ≤ 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    ⟨le_refl _, show (0 : ℝ) < 1 by norm_num⟩ (he h')
  exact absurd (congrArg Subtype.val h2) (by norm_num)

/-- The word depends on the conjugacy class alone: every conjugate represents the same circle. -/
theorem isCurveWord_conj [T2Space S]
    {o : Manifold.Orientation (𝓡 2) S} (e : FatGraph P o) {c : Set S}
    {w : FreeGroup (Fin n)} (h : IsCurveWord e c w) (v : FreeGroup (Fin n)) :
    IsCurveWord e c (v * w * v⁻¹) :=
  isCurveWordAlong_conj h v

/-- A circle is taken with either orientation: the inverse word represents it as well. -/
theorem isCurveWord_inv [T2Space S]
    {o : Manifold.Orientation (𝓡 2) S} (e : FatGraph P o) {c : Set S}
    {w : FreeGroup (Fin n)} (h : IsCurveWord e c w) : IsCurveWord e c w⁻¹ := by
  obtain ⟨γ, x, δ, β, hγ, hδ, hr, hh⟩ := h
  refine ⟨γ.symm, x, δ.symm, β, concatMk_symm hγ, injOn_symm hδ, ?_, ?_⟩
  · rw [Path.symm_range, hr]
  · refine Path.Homotopic.Quotient.eq.1 ?_
    have hh' := Path.Homotopic.Quotient.eq.2 hh.symm₂
    simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans] at hh'
    rw [← Path.map_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc]
    exact hh'

/-- What a word represents on a surface is a circle. -/
theorem nonempty_homeomorph_circle {n : ℕ} {P : Surface.GluingPattern n} {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
    [T2Space S] {o : Manifold.Orientation (𝓡 2) S} (e : FatGraph P o) {c : Set S}
    {w : FreeGroup (Fin n)} : IsCurveWord e c w → Nonempty (c ≃ₜ Circle) := by
  rintro ⟨-, x, δ, -, -, hδ, rfl, -⟩
  obtain ⟨f, hf⟩ := Published3.exists_circlePath_eq (γ := δ.toContinuousMap)
    (δ.source.trans δ.target.symm)
  have hv (t : unitInterval) : f (Circle.exp (2 * Real.pi * t)) = δ t := DFunLike.congr_fun hf t
  have hr : range f = range δ := by
    refine (range_subset_iff.2 fun z => ?_).antisymm (range_subset_iff.2 fun t => ⟨_, hv t⟩)
    obtain ⟨t, -, rfl⟩ := Published3.exists_exp_eq z
    exact ⟨t, (hv t).symm⟩
  have hi : Function.Injective f := fun y z hyz => by
    obtain ⟨s, hs, rfl⟩ := Published3.exists_exp_eq y
    obtain ⟨t, ht, rfl⟩ := Published3.exists_exp_eq z
    rw [hδ ⟨s.2.1, hs⟩ ⟨t.2.1, ht⟩ ((hv s).symm.trans (hyz.trans (hv t)))]
  exact ⟨(Homeomorph.setCongr hr.symm).trans
    (f.continuous.isClosedEmbedding hi).isEmbedding.toHomeomorph.symm⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] in
/-- A point of the sphere is no circle. -/
theorem not_isCurveWord_point :
    ∀ (o : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (e : FatGraph (standardPattern 0) o) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ¬ IsCurveWord e {x} 1 := by
  rintro o e x ⟨γ, y, δ, β, -, hδ, hc, -⟩
  have hx : ∀ t, δ t = x := fun t => (hc ▸ mem_range_self t : δ t ∈ ({x} : Set _))
  have h' := hδ ⟨show (0 : ℝ) ≤ 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    ⟨le_refl _, show (0 : ℝ) < 1 by norm_num⟩
    ((hx ⟨1 / 2, by norm_num, by norm_num⟩).trans (hx 0).symm)
  exact absurd (congrArg Subtype.val h') (by norm_num)

section MarkedPoints

/-- A marked point lies inside a plaquette: less a point of the disc left over, the torus carries
the fat graph with the loops `a`, `b` as well, with a plaquette that is not compact. -/
theorem exists_fatGraph_puncture (o : Manifold.Orientation (𝓡 2) (Manifold.FlatTorus 2)) :
    ∃ (U : TopologicalSpace.Opens (Manifold.FlatTorus 2))
      (e : FatGraph (standardPattern 1) (o.restrictOpens U)),
      ∃ x ∈ (range e.toMap)ᶜ, ¬ IsCompact (connectedComponentIn (range e.toMap)ᶜ x) := by
  have : PreconnectedSpace (Manifold.FlatTorus 2) :=
    (inferInstanceAs (PreconnectedSpace (Fin 2 → AddCircle (1 : ℝ))))
  obtain ⟨e⟩ := nonempty_fatGraph_torus o
  obtain ⟨φ⟩ := FurtherTheory.FatGraph.nonempty_compl_homeomorph one_pos e.isFatGraphEmbedding
  obtain ⟨U, f, hf, hnc⟩ :=
    FurtherTheory.FatGraph.isFatGraphEmbedding_puncture e.isFatGraphEmbedding φ
  exact ⟨U, ⟨f, hf⟩, hnc⟩

/-- No plaquette has two marked points: less two points of the disc left over, the same embedded
graph of the torus is no fat graph, though everything else holds. -/
theorem exists_puncture_two_not (o : Manifold.Orientation (𝓡 2) (Manifold.FlatTorus 2)) :
    ∃ (U : TopologicalSpace.Opens (Manifold.FlatTorus 2))
      (e : FatGraph (standardPattern 1) o) (f : C(GluingPattern.Carrier.{0} (standardPattern 1), U)),
      (∀ m, (f m : Manifold.FlatTorus 2) = e.toMap m) ∧ Topology.IsOpenEmbedding f ∧
      IsLocalDiffeomorph (orthantCorners ∅) (𝓡 2) ∞ f ∧
      (Manifold.orientationOfAtlasEq (I := orthantCorners ∅)
        (GluingPattern.atlas_eq_proj.{0} (standardPattern 1))
        ((Manifold.Orientation.euclidean 2).toFun 0)).Reverses (o.restrictOpens U) f ∧
      IsCompact (closure (range f)) ∧ ¬ IsFatGraphEmbedding (o.restrictOpens U) f := by
  have : PreconnectedSpace (Manifold.FlatTorus 2) :=
    (inferInstanceAs (PreconnectedSpace (Fin 2 → AddCircle (1 : ℝ))))
  obtain ⟨e⟩ := nonempty_fatGraph_torus o
  obtain ⟨φ⟩ := FurtherTheory.FatGraph.nonempty_compl_homeomorph one_pos e.isFatGraphEmbedding
  obtain ⟨U, f, hfe, hfo, hfd, hfr, hfc, hf⟩ :=
    FurtherTheory.FatGraph.not_isFatGraphEmbedding_puncture_two e.isFatGraphEmbedding φ
  exact ⟨U, e, f, hfe, hfo, hfd, hfr, hfc, hf⟩

/-- On a closed surface of positive genus the standard pattern has one plaquette, a closed disc. -/
theorem nonempty_plaquette_closed {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    [T2Space S] [PreconnectedSpace S] : ∀ g : ℕ, 0 < g → ∀ (o : Manifold.Orientation (𝓡 2) S)
      (e : FatGraph (standardPattern g) o), Nonempty (↥(range e.toMap)ᶜ ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  fun _ hg _ e => FurtherTheory.FatGraph.nonempty_compl_homeomorph hg e.isFatGraphEmbedding

/-- A word in the loops round marked points represents a circle on every punctured surface: on two
annuli the product `a b` is simple from the boundary, though `b a` is not. -/
theorem isSimpleLoopWord_product :
    IsSimpleLoopWord (standardPattern 0 2)
      (FreeGroup.of (0 : Fin (2 * 0 + 2)) * FreeGroup.of 1) :=
  FurtherTheory.FatGraph.isSimpleLoopWord_annuli

/-- So `a b` represents a circle on every fat graph with this pattern. -/
theorem exists_isCurveWord_product [T2Space S] {o : Manifold.Orientation (𝓡 2) S}
    (e : FatGraph (standardPattern 0 2) o) :
    ∃ c : Set S, c.Nontrivial ∧
      IsCurveWord e c (FreeGroup.of (0 : Fin (2 * 0 + 2)) * FreeGroup.of 1) :=
  isCurveWord_of_isSimpleLoopWord e isSimpleLoopWord_product

/-- The square of `a` represents no circle on the torus. -/
theorem not_isCurveWord_sq : ∀ (o : Manifold.Orientation (𝓡 2) (Manifold.FlatTorus 2))
    (e : FatGraph (standardPattern 1) o) (c : Set (Manifold.FlatTorus 2)),
    ¬ IsCurveWord e c (FreeGroup.of (0 : Fin (2 * 1)) * FreeGroup.of 0) := by
  rintro o e c ⟨γ, y, δ, β, hγ, hδ, -, hh⟩
  let x := e.toMap (basePoint (standardPattern 1))
  let Φ := (Concat.map e.toMap rfl).comp (graphClassHom (standardPattern 1))
  let u : Fin 2 → ℤ := fun i =>
    Multiplicative.toAdd (turnsHom x i (Φ (FreeGroup.of (0 : Fin (2 * 1)))))
  have h2 : ∀ i, turnsHom x i (Concat.mk (γ.map e.toMap.continuous)) =
      Multiplicative.ofAdd (u i + u i) := fun i => by
    have h2 : Concat.mk (γ.map e.toMap.continuous) =
        Φ (FreeGroup.of (0 : Fin (2 * 1)) * FreeGroup.of 0) := by
      show _ = Concat.map e.toMap rfl (graphClassHom _ _)
      rw [← hγ, map_concat_mk]
    rw [h2, map_mul, map_mul]
    exact (congrArg₂ (· * ·) (ofAdd_toAdd _).symm (ofAdd_toAdd _).symm).trans (ofAdd_add _ _).symm
  refine not_injOn_of_turns_double δ (u := u) (fun hu => ?_) (fun i => ?_) hδ
  · obtain ⟨v, -, hv, -⟩ := exists_crossing_maps e.isFatGraphEmbedding.1
    have h1 : Φ (FreeGroup.of (0 : Fin (2 * 1))) = 1 := injective_turnsHom x (funext fun i => by
      show turnsHom x i _ = turnsHom x i 1
      rw [map_one]
      exact Multiplicative.toAdd.injective ((congrFun hu i).trans toAdd_one.symm))
    refine hv ?_
    change FundamentalGroup.Concat.map v rfl (Φ (FreeGroup.of 0)) = 1
    rw [h1, map_one]
  · rw [← h2 i, ← turnsHom_basepointChange β.symm (Concat.mk δ) i]
    refine congrArg (turnsHom x i) ?_
    show Concat.mk (β.symm.symm.trans (δ.trans β.symm)) = _
    refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
    rw [Path.Homotopic.Quotient.eq.2 hh, Path.symm_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

end MarkedPoints

section PunctureLoops

/-- The plane is the sphere less a marked point: it carries the fat graph with one loop round it,
whose two plaquettes are a closed disc and a closed disc round the marked point. -/
theorem exists_fatGraph_annulus :
    ∀ o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      ∃ e : FatGraph (standardPattern 0 1) o,
        range e.toMap = Metric.ball 0 3 \ Metric.closedBall 0 1 ∧
        ∃ x ∈ (range e.toMap)ᶜ, ¬ IsCompact (connectedComponentIn (range e.toMap)ᶜ x) :=
  FurtherTheory.FatGraph.exists_fatGraphEmbedding_annulus

/-- The function `x + x |x|`. -/
noncomputable def bend (x : ℝ) : ℝ := x + x * |x|

theorem hasDerivAt_bend (x : ℝ) : HasDerivAt bend (1 + 2 * |x|) x := by
  refine (hasDerivAt_id x).add ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : HasDerivAt (fun y : ℝ => y * -y) (1 * -x + x * -1) x :=
      (hasDerivAt_id x).mul (hasDerivAt_id x).neg
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by rw [abs_of_neg hx]; ring)
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [abs_of_neg hy]
  · rw [abs_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    simpa using (Asymptotics.isBigO_refl (fun x : ℝ => x) (nhds 0)).mul_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).2 (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero))
  · have h1 : HasDerivAt (fun y : ℝ => y * y) (1 * x + x * 1) x :=
      (hasDerivAt_id x).mul (hasDerivAt_id x)
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by rw [abs_of_pos hx]; ring)
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [abs_of_pos hy]

theorem contDiff_bend : ContDiff ℝ 1 bend := by
  refine contDiff_one_iff_deriv.2 ⟨fun x => (hasDerivAt_bend x).differentiableAt, ?_⟩
  rw [show deriv bend = fun x => 1 + 2 * |x| from funext fun x => (hasDerivAt_bend x).deriv]
  fun_prop

theorem strictMono_bend : StrictMono bend :=
  strictMono_of_deriv_pos fun x => by rw [(hasDerivAt_bend x).deriv]; positivity

theorem surjective_bend : Function.Surjective bend := by
  refine contDiff_bend.continuous.surjective ?_ ?_
  · refine Filter.tendsto_atTop_mono' _ ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop 0] with x hx
    exact le_add_of_nonneg_right (by positivity)
  · refine Filter.tendsto_atBot_mono' _ ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_le_atBot 0] with x hx
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hx (abs_nonneg x))

/-- The function `x + x |x|`, as a homeomorphism of the line. -/
noncomputable def bendHomeomorph : ℝ ≃ₜ ℝ :=
  (strictMono_bend.orderIsoOfSurjective bend surjective_bend).toHomeomorph

theorem contDiff_bendHomeomorph_symm : ContDiff ℝ 1 bendHomeomorph.symm :=
  bendHomeomorph.contDiff_symm_deriv (f' := fun x => 1 + 2 * |x|) (fun x => by positivity)
    hasDerivAt_bend contDiff_bend

/-- The homeomorphism `(x, y) ↦ (x + x |x|, y)` of the plane. -/
noncomputable def planeBend : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun q := !₂[bend (q 0), q 1]
  invFun q := !₂[bendHomeomorph.symm (q 0), q 1]
  left_inv q := by
    ext i
    fin_cases i
    · exact bendHomeomorph.symm_apply_apply (q 0)
    · rfl
  right_inv q := by
    ext i
    fin_cases i
    · exact bendHomeomorph.apply_symm_apply (q 0)
    · rfl
  continuous_toFun := by
    have := contDiff_bend.continuous
    fun_prop
  continuous_invFun := by
    have := bendHomeomorph.symm.continuous
    fun_prop

theorem contDiff_planeBend : ContDiff ℝ 1 planeBend := by
  have h (i : Fin 2) : ContDiff ℝ 1 fun q : EuclideanSpace ℝ (Fin 2) => q i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_bend.comp (h 0)
  · exact h 1

theorem contDiff_planeBend_symm : ContDiff ℝ 1 planeBend.symm := by
  have h (i : Fin 2) : ContDiff ℝ 1 fun q : EuclideanSpace ℝ (Fin 2) => q i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_bendHomeomorph_symm.comp (h 0)
  · exact h 1

theorem preserves_planeBend :
    (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2) planeBend := by
  intro q
  refine (Manifold.Orientation.preservesAt_ofModel_self_iff planeBend q _).2 ?_
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((1 + 2 * |q 0|) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single 0 1) + (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)
  have hd : HasFDerivAt planeBend D q := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · refine ((hasDerivAt_bend (q 0)).comp_hasFDerivAt q
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_
      ext v
      simp [D]
    · refine (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.congr_fderiv ?_
      ext v
      simp [D]
  rw [hd.fderiv, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, D]
  positivity

/-- A fat graph is smooth: bent by a homeomorphism of the plane that is only once continuously
differentiable, the annulus is no fat graph, though everything else holds. -/
theorem exists_not_isFatGraphEmbedding_of_not_smooth :
    ∃ e : C(GluingPattern.Carrier.{0} (standardPattern 0 1), EuclideanSpace ℝ (Fin 2)),
      Topology.IsOpenEmbedding e ∧ IsLocalDiffeomorph (orthantCorners ∅) (𝓡 2) 1 e ∧
      (Manifold.orientationOfAtlasEq (I := orthantCorners ∅)
        (GluingPattern.atlas_eq_proj.{0} (standardPattern 0 1))
        ((Manifold.Orientation.euclidean 2).toFun 0)).Reverses
          (Manifold.Orientation.euclidean 2) e ∧
      IsCompact (closure (range e)) ∧
      (∀ x ∈ (range e)ᶜ, IsPlaquette ↥(connectedComponentIn (range e)ᶜ x)) ∧
      ¬ IsFatGraphEmbedding (Manifold.Orientation.euclidean 2) e := by
  obtain ⟨⟨e, he⟩, hr, -⟩ := exists_fatGraph_annulus (Manifold.Orientation.euclidean 2)
  obtain ⟨h1, h2, h3, h4, h5⟩ := he
  have hcompl : (range (planeBend ∘ e))ᶜ = planeBend '' (range e)ᶜ := by
    rw [range_comp, image_compl_eq planeBend.bijective]
  refine ⟨⟨planeBend ∘ e, planeBend.continuous.comp e.continuous⟩,
    planeBend.isOpenEmbedding.comp h1, ?_,
    Manifold.Orientation.reverses_comp_of_preserves_of_reverses (f := e) (g := planeBend)
      preserves_planeBend h3, ?_, ?_, ?_⟩
  · intro m
    obtain ⟨Φ, hm, hΦ⟩ := h2 m
    have h6 : IsLocalDiffeomorphAt (orthantCorners ∅) (𝓡 2) 1 e m :=
      ⟨⟨Φ.toPartialEquiv, Φ.open_source, Φ.open_target, Φ.contMDiffOn_toFun.of_le (by simp),
        Φ.contMDiffOn_invFun.of_le (by simp)⟩, hm, hΦ⟩
    exact h6.comp (𝓡 2) _ (Diffeomorph.isLocalDiffeomorph (n := 1) ⟨planeBend.toEquiv,
      contDiff_planeBend.contMDiff, contDiff_planeBend_symm.contMDiff⟩ (e m))
  · show IsCompact (closure (range (planeBend ∘ e)))
    rw [range_comp, ← planeBend.image_closure]
    exact h4.image planeBend.continuous
  · show ∀ x ∈ (range (planeBend ∘ e))ᶜ,
      IsPlaquette ↥(connectedComponentIn (range (planeBend ∘ e))ᶜ x)
    rw [hcompl]
    rintro _ ⟨x, hx, rfl⟩
    rw [← planeBend.image_connectedComponentIn hx]
    have φ := (planeBend.image (connectedComponentIn (range e)ᶜ x)).symm
    exact (h5 x hx).imp (fun ⟨ψ⟩ => ⟨φ.trans ψ⟩) fun ⟨ψ⟩ => ⟨φ.trans ψ⟩
  · rintro ⟨-, h, -⟩
    obtain ⟨m, hm⟩ : !₂[0, 2] ∈ range e := by
      rw [hr]
      simp [EuclideanSpace.norm_eq]
      norm_num
    have h6 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ planeBend (e m) := by
      refine (ContMDiffAt.comp (e m) (g := planeBend ∘ e) (h _).contMDiffAt
        (h2 m).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(h2 m).localInverse_eventuallyEq_right] with q hq
      exact (congrArg planeBend hq).symm
    rw [hm] at h6
    have h7 : ContDiffAt ℝ ∞ bend 0 := by
      have h8 : ContDiff ℝ ∞ fun t : ℝ => (!₂[t, 2] : EuclideanSpace ℝ (Fin 2)) := by
        refine contDiff_euclidean.2 fun i => ?_
        fin_cases i
        · exact contDiff_id
        · exact contDiff_const
      exact (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contDiffAt.comp 0
        (h6.contDiffAt.comp 0 h8.contDiffAt)
    have h9 : DifferentiableAt ℝ (fun x => 2⁻¹ * (fderiv ℝ bend x 1 - 1)) 0 :=
      (((((contDiffAt_infty.1 h7 2).fderiv_right (m := 1)
        one_add_one_eq_two.le).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const 1)).sub_const 1).const_mul _
    refine not_differentiableAt_abs_zero (h9.congr_of_eventuallyEq (.of_forall fun x => ?_))
    simp [(hasDerivAt_bend x).deriv]

/-- The loop of every band is simple. -/
theorem isSimpleLoopWord_of : ∀ {n : ℕ} (P : Surface.GluingPattern n) (i : Fin n),
    IsSimpleLoopWord P (FreeGroup.of i) :=
  fun P i => FurtherTheory.FatGraph.isSimpleLoopWord_loop P i

/-- So the loop round the marked point represents a circle of the plane. -/
theorem exists_isCurveWord_annulus :
    ∀ o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      ∃ (e : FatGraph (standardPattern 0 1) o) (c : Set (EuclideanSpace ℝ (Fin 2))),
        c.Nontrivial ∧ IsCurveWord e c (FreeGroup.of (0 : Fin (2 * 0 + 1))) := fun o => by
  obtain ⟨e, -⟩ := exists_fatGraph_annulus o
  exact ⟨e, isCurveWord_of_isSimpleLoopWord e
    (isSimpleLoopWord_of (standardPattern 0 1) (0 : Fin (2 * 0 + 1)))⟩

/-- Through both loops of a handle and round a marked point: `b a l` is simple from the boundary,
the loops of the first handle being `b`, `a` in the order of their first feet. -/
theorem isSimpleLoopWord_punctureLoop :
    IsSimpleLoopWord (standardPattern 1 1)
      (FreeGroup.of (0 : Fin (2 * 1 + 1)) * FreeGroup.of 1 * FreeGroup.of 2) :=
  FurtherTheory.FatGraph.isSimpleLoopWord_mul_puncturedTorus

/-- The example `l b a` of Alekseev and Schomerus represents a circle, the same as its rotation
`b a l`: the word depends on the conjugacy class alone. -/
theorem exists_isCurveWord_punctureLoop : ∀ [T2Space S] (o : Manifold.Orientation (𝓡 2) S)
    (e : FatGraph (standardPattern 1 1) o), ∃ c, c.Nontrivial ∧
      IsCurveWord e c
        (FreeGroup.of (2 : Fin (2 * 1 + 1)) * (FreeGroup.of 0 * FreeGroup.of 1)) ∧
      IsCurveWord e c (FreeGroup.of (0 : Fin (2 * 1 + 1)) * FreeGroup.of 1 * FreeGroup.of 2) := by
  intro _ o e
  obtain ⟨c, hn, hc⟩ := isCurveWord_of_isSimpleLoopWord e isSimpleLoopWord_punctureLoop
  refine ⟨c, hn, ?_, hc⟩
  have h := isCurveWord_conj e hc (FreeGroup.of (2 : Fin (2 * 1 + 1)))
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using h

/-- Seen from the vertex in the plane of the pattern, the cilium and the half-edges in their
linear order follow each other counterclockwise. -/
theorem halfEdges_counterclockwise : ∀ {n : ℕ} (k l : Fin (2 * n)), k < l →
    (let u := footVec k 0 - baseVec; let v := footVec l 0 - baseVec
     let c : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
     0 < u 0 * v 1 - u 1 * v 0 ∧ 0 < u 0 * c 1 - u 1 * c 0 ∧ 0 < v 0 * c 1 - v 1 * c 0) := by
  intro n k l h
  have hkl : ((k : ℕ) : ℝ) < (l : ℕ) := Nat.cast_lt.2 h
  have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩ <;> simp [footVec, baseVec] <;> linarith

end PunctureLoops

end Notion

end DefectTQFT.AGS.FatGraphSanity
