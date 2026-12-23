/-
Parametrised closed walls as the middle of their thickening.
-/
import Canon.DefectTQFT.RTDefect.Clauses
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.SingleWall.Middle
import Canon.DefectTQFT.RTDefect.Proofs.LocalModels.RoomPattern
import Canon.DefectTQFT.RTDefect.Proofs.Realisation.FrontPropagation
import Canon.DefectTQFT.RTDefect.Proofs.Value.Laws
import Canon.Lemmas.DefectTQFT.Bord.ProductLinks
import Canon.Lemmas.FieldTheoryResults.RTDefect.EndUndo
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.ThickeningSide

/-!
# Parametrised closed walls as the middle of their thickening

A defect cobordism between surfaces of one region, with closed walls of one label and no other
stratum below the top, smoothly parametrised by a thickening, has as walls with external collars, up
to a homeomorphism relative to the ends that preserves orientation, the middle of the thickening
with the side of the normal as front.

## Main results

* `FieldTheoryResults.RTDefect.eventually_front_eq_middle`: the front of the realised wall is the side of
  the normal.
* `FieldTheoryResults.RTDefect.exists_isCarried_thickenedMiddle`: the homeomorphism.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory AbstractSimplicialComplex
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsWallParametrisation)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : DefectData.{w} 3} {S S' : DefectSurface D} {M : DefectCobordism S S'}
  {x : D.Label 2} {r : D.Label 3}
  {F : BordismB.ClosedOrientedManifold 2}
  {Φ : F.carrier × ℝ → M.toExtendedBordismB.toBordismB.carrier}
  {col : D.Label 2 → Option (WallAlgebra θ)} {A : WallAlgebra θ}

/-- Weights of sum one at some vertices leave nothing to the others. -/
private theorem eq_zero_of_sum_eq_one {n m : ℕ} {v : Fin m → Fin n} (hv : Function.Injective v)
    {z : Fin n → ℝ} (hz : z ∈ stdSimplex ℝ (Fin n)) (hsum : ∑ i, z (v i) = 1) {p : Fin n}
    (hp : p ∉ range v) : z p = 0 := by
  have h1 := hz.2
  rw [← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image v)),
    Finset.sum_image fun _ _ _ _ e => hv e, hsum, add_eq_right] at h1
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hz.1 i).1 h1 p
    (Finset.mem_sdiff.2 ⟨Finset.mem_univ p, fun h => hp (by simpa using h)⟩)

/-- The strata of dimension two have the label of the walls. -/
theorem eq_of_label_wall
    (hM : ∀ s y, M.shape.complex.label s = some y → y = ⟨2, x⟩ ∨ y = ⟨3, r⟩) {s : Finset ℕ}
    {y : D.Label 2} (hs : M.shape.complex.label s = some ⟨2, y⟩) : y = x := by
  rcases hM s _ hs with h | h
  · exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
  · exact absurd (congrArg Sigma.fst h) (show ¬ (2 : Fin 4) = 3 by decide)

/-- A bordism with closed walls and regions only has no lower strata. -/
theorem hasNoLowerStrata_of_walls
    (hM : ∀ s y, M.shape.complex.label s = some y → y = ⟨2, x⟩ ∨ y = ⟨3, r⟩) :
    HasNoLowerStrata M.shape.complex := fun s y hs => by
  rcases hM s y hs with rfl | rfl
  exacts [le_rfl, (by decide : (2 : Fin 4) ≤ 3)]

/-- Between surfaces of one region the vertices of the walls lie off the ends. -/
theorem notMem_ends_of_isBulk (hS : S.IsBulk r) (hS' : S'.IsBulk r) {v : ℕ} {y : D.Label 2}
    (hv : M.shape.complex.label {v} = some ⟨2, y⟩) :
    v ∉ M.shape.inMap '' S.shape.complex.vertices ∧
      v ∉ M.shape.outMap '' S'.shape.complex.vertices := by
  have key : ∀ {R : DefectSurface D} (_ : R.IsBulk r) {f : ℕ → ℕ}
      (_ : ∀ s ∈ R.shape.complex.faces, M.shape.complex.label (s.image f) =
        R.shape.complex.label s), v ∉ f '' R.shape.complex.vertices := by
    rintro R hR f hf ⟨u, hu, rfl⟩
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hu)
    have h := (hf _ hu).trans (hl.trans (congrArg some (hR _ _ hl)))
    rw [Finset.image_singleton, hv] at h
    exact absurd (congrArg Sigma.fst (Option.some.inj h)) (show ¬ (2 : Fin 4) = 3 by decide)
  exact ⟨key hS M.shape.label_in, key hS' M.shape.label_out⟩

/-- Between surfaces of one region every point of a wall has a wall vertex. -/
theorem exists_isWallVertex_of_isBulk (hD : HasTwoSidedWalls D) (hS : S.IsBulk r)
    (hS' : S'.IsBulk r)
    (hM : ∀ s y, M.shape.complex.label s = some y → y = ⟨2, x⟩ ∨ y = ⟨3, r⟩)
    {q : M.shape.complex.Space} {y : D.Label 2}
    (hq : M.shape.complex.labelAt q = some ⟨2, y⟩) :
    ∃ v, 0 < q.1 v ∧ IsWallVertex M.shape.complex v := by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces q.2.2.2.1
  have hv' := mem_vertices_of_mem q.2.2.2.1 hv
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hv')
  have hlv : M.shape.complex.label {v} = some ⟨2, y⟩ := by
    rcases M.shape.frontier hq (Finset.singleton_subset_iff.2 hv) hl with rfl | hlt
    · exact hl
    · exact absurd hlt (not_lt.2 (hasNoLowerStrata_of_walls hM _ _ hl))
  obtain ⟨hi, ho⟩ := notMem_ends_of_isBulk hS hS' hlv
  exact ⟨v, (q.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support q v).2 hv),
    isWallVertex_of_isModelledAt (by norm_num) M.shape.frontier (hasNoLowerStrata_of_walls hM) hD hq
      hv (M.shape.isModelled v hv' hi ho)⟩

/-- The facts of a parametrisation of the wall: the vertices of the surface name those of the
wall, and the points of the wall are those of the surface with the same weights. -/
private structure IsWallReading (M : DefectCobordism S S') (x : D.Label 2)
    (Φ : F.carrier × ℝ → M.toExtendedBordismB.toBordismB.carrier)
    (T₀ : TriangulationB F.carrier) (w : Fin T₀.numVertices → Fin M.triangulation.numVertices) :
    Prop where
  thickening : IsThickening M.toExtendedBordismB.toBordismB.orientation Φ
  isOfClass : TriangulationB.IsOfClass (𝓡 2) 1 T₀
  injective : Function.Injective w
  label_image : ∀ t ∈ T₀.faces,
    M.shape.complex.label (t.image fun a => M.vertex (w a)) = some ⟨2, x⟩
  apply_eq : ∀ (y : ↥(⋃ s ∈ T₀.faces, closedFace s))
    (z : ↥(⋃ s ∈ M.triangulation.faces, closedFace s)),
    (∀ a, (z : Fin M.triangulation.numVertices → ℝ) (w a) = (y : Fin T₀.numVertices → ℝ) a) →
      Φ (T₀.toHomeomorph y, 0) = M.triangulation.toHomeomorph z
  sign : ∀ a : Fin 3 → Fin T₀.numVertices, StrictMono (fun j => M.vertex (w (a j))) →
    Finset.univ.image a ∈ T₀.faces → HasSimplexSign T₀ F.orientation a
      (M.shape.complex.orient (Finset.univ.image fun j => M.vertex (w (a j))))
  exists_preimage : ∀ q : M.shape.complex.Space,
    M.shape.complex.labelAt q = some ⟨2, x⟩ →
      ∃ p, bordismSpace M q = Φ (p, 0)

private theorem exists_isWallReading
    (hM : ∀ s y, M.shape.complex.label s = some y → y = ⟨2, x⟩ ∨ y = ⟨3, r⟩)
    (hΦ : IsWallParametrisation M F Φ) : ∃ T₀ w, IsWallReading M x Φ T₀ w := by
  classical
  obtain ⟨hth, T₀, w, hT₀, hw, hfaces, hcover, hmap, hsign⟩ := hΦ
  refine ⟨T₀, w, hth, hT₀, hw, fun t ht => ?_, hmap, hsign, fun q hq => ?_⟩
  · obtain ⟨y, hy⟩ := ((hfaces t).1 ht).2
    rwa [eq_of_label_wall hM hy] at hy
  · have hu : Function.Injective fun a => M.vertex (w a) := M.isRealisation.2.1.comp hw
    set s := M.shape.complex.support q.1
    set t := Finset.univ.filter fun a => M.vertex (w a) ∈ s
    have hts : t.image (fun a => M.vertex (w a)) = s := Finset.ext fun p => ⟨fun hp => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact (Finset.mem_filter.1 ha).2, fun hp => by
      obtain ⟨a, rfl⟩ := hcover s x hq (Finset.mem_coe.2 hp)
      exact Finset.mem_image_of_mem (fun a => M.vertex (w a))
        (Finset.mem_filter.2 ⟨Finset.mem_univ a, hp⟩)⟩
    have hne : t.Nonempty := by
      obtain ⟨p, hp⟩ := nonempty_of_mem_faces q.2.2.2.1
      rw [show M.shape.complex.support q.1 = _ from hts.symm] at hp
      obtain ⟨a, ha, -⟩ := Finset.mem_image.1 hp
      exact ⟨a, ha⟩
    have h0 : ∀ a ∉ t, q.1 (M.vertex (w a)) = 0 := fun a ha =>
      eq_zero_of_support_subset q subset_rfl fun h =>
        ha (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)
    have hy : (fun a => q.1 (M.vertex (w a))) ∈ ⋃ s ∈ T₀.faces, closedFace s :=
      mem_biUnion ((hfaces t).2 ⟨hne, x, hts.symm ▸ hq⟩) ⟨⟨fun a => q.2.1 _, by
        rw [← Finset.sum_subset (Finset.subset_univ t) fun a _ ha => h0 a ha,
          ← Finset.sum_image (f := q.1) fun _ _ _ _ e => hu e, hts]
        exact sum_eq_one _ q (Finset.filter_subset _ _) subset_rfl⟩, h0⟩
    refine ⟨T₀.toHomeomorph ⟨_, hy⟩, (realise_eq M.isRealisation q
      ⟨_, mem_stdRealization_of_realisation M.isRealisation q⟩ fun _ => rfl).trans ?_⟩
    exact (hmap _ _ fun a => rfl).symm

variable {T₀ : TriangulationB F.carrier}
  {w : Fin T₀.numVertices → Fin M.triangulation.numVertices}

/-- The point of the wall over a point of the surface. -/
private theorem exists_point_over (h : IsWallReading M x Φ T₀ w)
    (y : ↥(⋃ s ∈ T₀.faces, closedFace s)) :
    ∃ q : M.shape.complex.Space, bordismSpace M q = Φ (T₀.toHomeomorph y, 0) ∧
      (∀ a, q.1 (M.vertex (w a)) = (y : Fin T₀.numVertices → ℝ) a) ∧
      (∀ p, (∀ a, M.vertex (w a) ≠ p) → q.1 p = 0) ∧
      M.shape.complex.labelAt q = some ⟨2, x⟩ := by
  classical
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 y.2
  have hu : Function.Injective fun a => M.vertex (w a) := M.isRealisation.2.1.comp h.injective
  set pw : ℕ → ℝ := fun p => ∑ a, if M.vertex (w a) = p then (y : Fin T₀.numVertices → ℝ) a else 0
  have hpw : ∀ a, pw (M.vertex (w a)) = (y : Fin T₀.numVertices → ℝ) a := fun a => by
    simp only [pw]
    rw [Finset.sum_eq_single a (fun b _ hb => if_neg fun e => hb (hu e))
      (fun hn => absurd (Finset.mem_univ a) hn), if_pos rfl]
  have hpw0 : ∀ p, (∀ a, M.vertex (w a) ≠ p) → pw p = 0 := fun p hp =>
    Finset.sum_eq_zero fun a _ => if_neg (hp a)
  have hface : t.image (fun a => M.vertex (w a)) ∈ M.shape.complex.faces :=
    mem_faces.2 (by rw [h.label_image t ht]; rfl)
  have hmem : pw ∈ M.shape.complex.points := by
    refine mem_points_of_mem_faces hface (fun p => Finset.sum_nonneg fun a _ => ?_)
      (fun p hp => Finset.sum_eq_zero fun a _ => ?_) ?_
    · split_ifs
      exacts [hyt.1.1 a, le_rfl]
    · split_ifs with e
      exacts [hyt.2 a fun ha => hp (Finset.mem_image.2 ⟨a, ha, e⟩), rfl]
    · rw [Finset.sum_image fun _ _ _ _ e => hu e]
      simp only [hpw]
      rw [Finset.sum_subset (Finset.subset_univ t) fun a _ ha => hyt.2 a ha]
      exact hyt.1.2
  set q : M.shape.complex.Space := ⟨pw, hmem⟩
  refine ⟨q, ?_, hpw, hpw0, ?_⟩
  · refine (realise_eq M.isRealisation q
      ⟨_, mem_stdRealization_of_realisation M.isRealisation q⟩ fun _ => rfl).trans ?_
    exact (h.apply_eq y _ hpw).symm
  · set t' := t.filter fun a => (y : Fin T₀.numVertices → ℝ) a ≠ 0
    have hsupp : M.shape.complex.support q.1 = t'.image fun a => M.vertex (w a) := by
      ext p
      rw [← ne_zero_iff_mem_support, Finset.mem_image]
      constructor
      · intro hp
        obtain ⟨a, rfl⟩ : ∃ a, M.vertex (w a) = p := by
          by_contra! hno
          exact hp (hpw0 p hno)
        have hya : (y : Fin T₀.numVertices → ℝ) a ≠ 0 := hpw a ▸ hp
        exact ⟨a, Finset.mem_filter.2 ⟨by_contra fun ha => hya (hyt.2 a ha), hya⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact (hpw a).trans_ne (Finset.mem_filter.1 ha).2
    rw [labelAt, hsupp]
    refine h.label_image _ (T₀.down_closed t ht _ (Finset.filter_subset _ _) ?_)
    refine Finset.filter_nonempty_iff.2 (by_contra fun hno => ?_)
    push Not at hno
    have h1 := hyt.1.2
    rw [Finset.sum_eq_zero fun a _ => by
      by_cases ha : a ∈ t
      exacts [hno a ha, hyt.2 a ha]] at h1
    exact zero_ne_one h1

/-- The points of the wall are those of the middle of the thickening. -/
private theorem support_eq_middle
    (hM : ∀ s y, M.shape.complex.label s = some y → y = ⟨2, x⟩ ∨ y = ⟨3, r⟩)
    (hA : col x = some A) (h : IsWallReading M x Φ T₀ w) (ε : ℝ) :
    (thickenedMiddle Φ ε A).support = (complexPattern (bordismSpace M) col).support := by
  ext z
  rw [mem_support_complexPattern]
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨q, hq, -, -, hx⟩ := exists_point_over h (T₀.toHomeomorph.symm p)
    rw [T₀.toHomeomorph.apply_symm_apply] at hq
    refine ⟨x, A, ?_, hA⟩
    show M.shape.complex.labelAt ((bordismSpace M).symm (Φ (p, 0))) = _
    rw [← hq, Homeomorph.symm_apply_apply]
    exact hx
  · rintro ⟨y, B, hy, -⟩
    obtain rfl := eq_of_label_wall hM hy
    obtain ⟨p, hp⟩ := h.exists_preimage _ hy
    refine ⟨p, ?_⟩
    show Φ (p, 0) = z
    rw [← hp, Homeomorph.apply_symm_apply]

/-- Beside a triangle of the wall the front of the thickening is where the sign of the side is
positive. -/
private theorem frequently_side (h : IsWallReading M x Φ T₀ w) {ε : ℝ} (hε : 0 < ε)
    (hinj : InjOn Φ ((univ : Set F.carrier) ×ˢ Ioo (-ε) ε)) {a : Fin 3 → Fin T₀.numVertices}
    (hmono : StrictMono fun j => M.vertex (w (a j))) (ha : Finset.univ.image a ∈ T₀.faces)
    {qm : M.shape.complex.Space} (hqm : ∀ j, qm.1 (M.vertex (w (a j))) = 1 / 3)
    {d : ℕ} (hd : d ∉ Finset.univ.image fun j => M.vertex (w (a j))) {z : D.Label 3}
    (hz : M.shape.complex.label (insert d (Finset.univ.image fun j => M.vertex (w (a j)))) =
      some ⟨3, z⟩) :
    ∃ᶠ q in 𝓝 qm,
      M.shape.complex.support q.1 = insert d (Finset.univ.image fun j => M.vertex (w (a j))) ∧
      (bordismSpace M q ∈ (thickenedMiddle Φ ε A).front ↔
        sideSign M.shape.complex (Finset.univ.image fun j => M.vertex (w (a j))) d = 1) := by
  classical
  set R := Finset.univ.image fun j => M.vertex (w (a j)) with hR
  obtain ⟨hT, hvinj, hTfaces, hrange, horient⟩ := M.isRealisation
  have hRc : R.card = 3 := by
    rw [hR, Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  have hcard : (insert d R).card = 4 := by rw [Finset.card_insert_of_notMem hd, hRc]
  have hface : insert d R ∈ M.shape.complex.faces := mem_faces.2 (by rw [hz]; rfl)
  have hpre : ∀ i, ∃ p, M.vertex p = (insert d R).orderEmbOfFin hcard i := fun i =>
    hrange _ hface (Finset.mem_coe.2 (Finset.orderEmbOfFin_mem _ hcard i))
  choose v hv using hpre
  have hvmono : StrictMono (M.vertex ∘ v) := fun i j hij => by
    simpa only [Function.comp_apply, hv] using ((insert d R).orderEmbOfFin hcard).strictMono hij
  have hvimg : Finset.univ.image (M.vertex ∘ v) = insert d R := by
    rw [show M.vertex ∘ v = (insert d R).orderEmbOfFin hcard from funext hv]
    exact Finset.image_orderEmbOfFin_univ _ hcard
  have hvf : Finset.univ.image v ∈ M.triangulation.faces := by
    rw [hTfaces, Finset.image_image, hvimg]
    exact hface
  have hsign := horient v hvmono hvf
  rw [hvimg] at hsign
  obtain ⟨k, hk⟩ : ∃ k, (insert d R).orderEmbOfFin hcard k = d :=
    Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self d R)
  have hsucc : ∀ j, v (k.succAbove j) = w (a j) := fun j => by
    refine hvinj ?_
    have e1 := Finset.orderEmbOfFin_unique hRc
      (f := fun j => (insert d R).orderEmbOfFin hcard (k.succAbove j))
      (fun j => (Finset.mem_insert.1 (Finset.orderEmbOfFin_mem (insert d R) hcard _)).resolve_left
        fun e => Fin.succAbove_ne k j
          (((insert d R).orderEmbOfFin hcard).injective (e.trans hk.symm)))
      (((insert d R).orderEmbOfFin hcard).strictMono.comp (Fin.strictMono_succAbove k))
    have e2 := Finset.orderEmbOfFin_unique hRc
      (f := fun j => M.vertex (w (a j))) (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j))
      hmono
    rw [hv]
    exact (congrFun e1 j).trans (congrFun e2 j).symm
  have hvk : M.vertex (v k) = d := (hv k).trans hk
  have hnat : shuffleSign R {d} = (-1) ^ (3 - (k : ℕ)) := by
    have := shuffleSign_erase hcard k
    rwa [hk, Finset.erase_insert hd] at this
  have ht : T₀.IsTriangle (a 0) (a 1) (a 2) := by
    have hainj : Function.Injective a := fun i j e => hmono.injective (congrArg (M.vertex ∘ w) e)
    refine ⟨hainj.ne (by decide), hainj.ne (by decide), hainj.ne (by decide), ?_⟩
    convert ha using 1
    ext i
    simp [Fin.exists_fin_succ, eq_comm]
  have hσ : HasSimplexSign T₀ F.orientation ![a 0, a 1, a 2] (M.shape.complex.orient R) := by
    rw [show ![a 0, a 1, a 2] = a from funext fun j => by fin_cases j <;> rfl]
    exact h.sign a hmono ha
  have hcard4 : ∀ s ∈ M.triangulation.faces, s.card ≤ 4 := fun s hs => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 ((hTfaces s).1 hs))
    have h1 := M.shape.complex.card_le hy
    rw [Finset.card_image_of_injective _ hvinj] at h1
    have := y.1.isLt
    omega
  have hfaceq : ∀ q ∈ TriangulationB.cornerTriangle, ∀ zz : M.triangulation.complex.stdRealization,
      (∀ j, (zz : Fin M.triangulation.numVertices → ℝ) (v (k.succAbove j)) =
        (![1 - q 0 - q 1, q 0, q 1] : Fin 3 → ℝ) j) →
      (zz : Fin M.triangulation.numVertices → ℝ) (v k) = 0 →
      Φ (T₀.triangleMap (a 0) (a 1) (a 2) q, 0) = M.triangulation.toHomeomorph zz := by
    intro q hq zz h3 h0
    have hy := h.apply_eq (T₀.toHomeomorph.symm (T₀.triangleMap (a 0) (a 1) (a 2) q)) zz fun b => ?_
    · rwa [T₀.toHomeomorph.apply_symm_apply] at hy
    · show _ = T₀.coord _ b
      rw [TriangulationB.coord_triangleMap ht hq]
      obtain ⟨e0, e1, e2, eo⟩ := TriangulationB.trianglePoint_apply ht q
      by_cases hb : ∃ j, a j = b
      · obtain ⟨j, rfl⟩ := hb
        rw [← hsucc j, h3 j]
        fin_cases j <;> simp [e0, e1, e2]
      · rw [eo b fun hmem => hb (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl <;> exact ⟨_, rfl⟩)]
        obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 zz.2
        have hvi : Function.Injective v := fun i j e => hvmono.injective (congrArg M.vertex e)
        by_cases hwb : w b ∈ range v
        · obtain ⟨i, hi⟩ := hwb
          obtain rfl : i = k := by
            by_contra hne
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            exact hb ⟨j, h.injective ((hsucc j).symm.trans hi)⟩
          rw [← hi, h0]
        · refine eq_zero_of_sum_eq_one hvi hs.1 ?_ hwb
          rw [Fin.sum_univ_succAbove _ k, h0, Fin.sum_univ_three, h3, h3, h3]
          simp
          ring
  have hev := eventually_normal_pos_thickening h.thickening hT hcard4 h.isOfClass ht hσ hsign k
    hfaceq (N := (univ : Set F.carrier) ×ˢ Ioo (-ε) ε)
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, neg_lt_zero.2 hε, hε⟩)
  -- the points that leave the middle
  set pw : ℝ → ℕ → ℝ := fun t => ∑ i, (k.insertNth t ![1 / 3 - t, 1 / 3, 1 / 3] : Fin 4 → ℝ) i •
    (Pi.single (M.vertex (v i)) 1 : ℕ → ℝ) with hpw
  have hpwv : ∀ t i, pw t (M.vertex (v i)) =
      (k.insertNth t ![1 / 3 - t, 1 / 3, 1 / 3] : Fin 4 → ℝ) i := fun t i => by
    have e : ∀ j, M.vertex (v i) = M.vertex (v j) ↔ i = j := fun j => hvmono.injective.eq_iff
    simp [pw, Pi.single_apply, e]
  have hpw0 : ∀ t p, p ∉ insert d R → pw t p = 0 := fun t p hp => by
    simp only [hpw, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.smul_apply, Pi.single_eq_of_ne fun e : p = M.vertex (v i) => hp (by
      rw [e, hv i]
      exact Finset.orderEmbOfFin_mem _ hcard i), smul_zero]
  have hwpos : ∀ t ∈ Ico (0 : ℝ) (1 / 3), ∀ i,
      0 ≤ (k.insertNth t ![1 / 3 - t, 1 / 3, 1 / 3] : Fin 4 → ℝ) i ∧
      (0 < t → 0 < (k.insertNth t ![1 / 3 - t, 1 / 3, 1 / 3] : Fin 4 → ℝ) i) := fun t ht i => by
    refine k.succAboveCases ?_ (fun j => ?_) i
    · simpa using ht.1
    · fin_cases j <;> simp <;>
        (first | linarith [ht.2] | exact ⟨by linarith [ht.2], fun _ => by linarith [ht.2]⟩)
  have hmem : ∀ t ∈ Ico (0 : ℝ) (1 / 3), pw t ∈ M.shape.complex.points := fun t ht => by
    refine mem_points_of_mem_faces hface (fun p => ?_) (hpw0 t) ?_
    · by_cases hp : p ∈ insert d R
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hvimg.symm ▸ hp)
        exact (hpwv t i).symm ▸ (hwpos t ht i).1
      · exact (hpw0 t p hp).ge
    · rw [← hvimg, Finset.sum_image fun _ _ _ _ e => hvmono.injective e]
      simp only [Function.comp_apply, hpwv]
      rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_three]
      simp
      ring
  have hpw00 : pw 0 = qm.1 := by
    funext p
    have hsum : ∑ p ∈ R, qm.1 p = 1 := by
      rw [hR, Finset.sum_image fun _ _ _ _ e => hmono.injective e]
      simp only [hqm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hoff : ∀ p ∉ R, qm.1 p = 0 := fun p hp => by
      by_cases hps : p ∈ M.shape.complex.support qm.1
      · have h1 := sum_eq_one M.shape.complex qm (Finset.union_subset
          (fun p hp => subset_vertexFinset hface (Finset.mem_insert_of_mem hp))
          (Finset.filter_subset _ _) : R ∪ M.shape.complex.support qm.1 ⊆ _)
          Finset.subset_union_right
        rw [← Finset.sum_sdiff (Finset.subset_union_left (s₁ := R)), hsum, add_eq_right] at h1
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => qm.2.1 i).1 h1 p
          (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hps, hp⟩)
      · exact eq_zero_of_support_subset qm subset_rfl hps
    by_cases hp : p ∈ insert d R
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hvimg.symm ▸ hp)
      refine (hpwv 0 i).trans ?_
      obtain rfl | ⟨j, rfl⟩ := k.eq_self_or_eq_succAbove i
      · simp only [Fin.insertNth_apply_same, Function.comp_apply]
        rw [hvk]
        exact (hoff d hd).symm
      · simp only [Fin.insertNth_apply_succAbove, Function.comp_apply]
        rw [hsucc, hqm]
        fin_cases j <;> simp
    · rw [hpw0 0 p hp, hoff p fun hpR => hp (Finset.mem_insert_of_mem hpR)]
  have hpwc : Continuous pw := by
    simp only [hpw]
    refine continuous_finsetSum _ fun i _ => (show Continuous fun t : ℝ =>
      (k.insertNth t ![1 / 3 - t, 1 / 3, 1 / 3] : Fin 4 → ℝ) i from ?_).smul continuous_const
    refine k.succAboveCases ?_ (fun j => ?_) i
    · simp only [Fin.insertNth_apply_same]
      fun_prop
    · simp only [Fin.insertNth_apply_succAbove]
      fin_cases j <;> simp <;> fun_prop
  rw [frequently_nhds_iff]
  intro U hqU hU
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU
  have hO0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), pw t ∈ O :=
    nhdsWithin_le_nhds (hpwc.continuousAt.preimage_mem_nhds
    (hO.mem_nhds (by rw [hpw00]; exact (Set.ext_iff.1 hOU qm).2 hqU)))
  obtain ⟨t, ⟨hts, htO⟩, ht⟩ :=
    ((hev.and hO0).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num))).exists
  set q : M.shape.complex.Space := ⟨pw t, hmem t ⟨ht.1.le, ht.2⟩⟩ with hq
  refine ⟨q, (Set.ext_iff.1 hOU q).1 htO, ?_, ?_⟩
  · refine Finset.ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩
    · exact by_contra fun hn => (ne_zero_iff_mem_support q p).2 hp (hpw0 t p hn)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hvimg.symm ▸ hp)
      refine (ne_zero_iff_mem_support q _).1 ?_
      show pw t (M.vertex (v i)) ≠ 0
      rw [hpwv]
      exact ((hwpos t ⟨ht.1.le, ht.2⟩ i).2 ht.1).ne'
  · obtain ⟨p, s, hps, hpos, heq⟩ := hts
      ⟨_, mem_stdRealization_of_realisation M.isRealisation q⟩ fun i => hpwv t i
    have he : bordismSpace M q = Φ (p, s) :=
      (realise_eq M.isRealisation q _ fun _ => rfl).trans heq.symm
    rw [he, mem_front_thickenedMiddle hε hinj hps.2, sideSign_eq, hnat,
      show M.shape.complex.orient R * (M.shape.complex.orient (insert d R) * (-1) ^ (3 - (k : ℕ))) =
        M.shape.complex.orient (insert d R) * M.shape.complex.orient R * (-1) ^ (3 - (k : ℕ)) by
        rw [mul_left_comm, mul_assoc]]
    rcases Int.units_eq_one_or (M.shape.complex.orient (insert d R) * M.shape.complex.orient R *
      (-1) ^ (3 - (k : ℕ))) with e | e <;> rw [e] at hpos ⊢ <;> simp at hpos
    · simpa using hpos
    · exact iff_of_false (by linarith) (by decide)

/-- **The front of the wall is the side of the normal**, at every point of the wall. -/
theorem eventually_front_eq_middle (hD : HasTwoSidedWalls D) (hS : S.IsBulk r)
    (hS' : S'.IsBulk r)
    (hM : ∀ s y, M.shape.complex.label s = some y → y = ⟨2, x⟩ ∨ y = ⟨3, r⟩)
    (hΦ : IsWallParametrisation M F Φ) (hA : col x = some A) {ε : ℝ} (hε : 0 < ε)
    (hinj : InjOn Φ ((univ : Set F.carrier) ×ˢ Ioo (-ε) ε))
    (hloc : ∀ z ∈ (univ : Set F.carrier) ×ˢ Ioo (-ε) ε,
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ z) :
    (thickenedMiddle Φ ε A).support = (complexPattern (bordismSpace M) col).support ∧
    ∀ z ∈ (complexPattern (bordismSpace M) col).support,
      ∀ᶠ y in 𝓝 z, y ∈ (thickenedMiddle Φ ε A).front ↔
        y ∈ (complexPattern (bordismSpace M) col).front := by
  classical
  obtain ⟨T₀, w, h⟩ := exists_isWallReading hM hΦ
  have hsupp := support_eq_middle hM hA h ε
  refine ⟨hsupp, fun z hz => ?_⟩
  set P := M.shape.complex
  set W₁ := complexPattern (bordismSpace M) col
  set W₂ := thickenedMiddle Φ ε A
  have hvert : ∀ z ∈ W₁.support, ∃ v, 0 < ((bordismSpace M).symm z).1 v ∧ IsWallVertex P v := by
    rintro z ⟨y, B, hy, -⟩
    exact exists_isWallVertex_of_isBulk hD hS hS' hM hy
  have hW₁ : W₁.IsTameOn 3 univ := isTameOn_complexPattern zero_le_one rfl M.shape.frontier
    (hasNoLowerStrata_of_walls hM) fun z hz => hvert z hz.1
  have hW₂ : W₂.IsTameOn 3 univ :=
    isTameOn_thickenedMiddle hε h.thickening.1.continuous hinj hloc
  have hoff₁ : ∀ z ∈ W₁.support, z ∉ W₁.front := fun z ⟨y, B, hy, _⟩ hf => notMem_frontSet hy hf
  have hoff₂ : ∀ z ∈ W₂.support, z ∉ W₂.front := fun z => notMem_front_thickenedMiddle hε hinj
  -- a triangle of the surface over the point
  obtain ⟨p, rfl⟩ : ∃ p, Φ (p, 0) = z := hsupp.symm.subset hz
  obtain ⟨t₁, ht₁, hpt⟩ := mem_iUnion₂.1 (T₀.toHomeomorph.symm p).2
  obtain ⟨t, ht, htc, hsub⟩ := h.isOfClass.exists_top_containing ht₁
  rw [finrank_euclideanSpace_fin] at htc
  have hyt : (T₀.toHomeomorph.symm p : Fin T₀.numVertices → ℝ) ∈ closedFace t :=
    ⟨hpt.1, fun i hi => hpt.2 i fun h' => hi (hsub h')⟩
  set R := t.image fun a => M.vertex (w a)
  have hu : Function.Injective fun a => M.vertex (w a) := M.isRealisation.2.1.comp h.injective
  have hRc : R.card = 3 := by rw [Finset.card_image_of_injective _ hu, htc]
  have hpre : ∀ j, ∃ b ∈ t, M.vertex (w b) = R.orderEmbOfFin hRc j := fun j =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hRc j)
  choose a hat hva using hpre
  have hmono : StrictMono fun j => M.vertex (w (a j)) := fun i j hij => by
    simpa only [hva] using (R.orderEmbOfFin hRc).strictMono hij
  have hainj : Function.Injective a := fun i j e => hmono.injective (congrArg (M.vertex ∘ w) e)
  have haimg : Finset.univ.image a = t := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 fun j _ => hat j) (by
      rw [htc, Finset.card_image_of_injective _ hainj, Finset.card_univ, Fintype.card_fin])
  have hRa : (Finset.univ.image fun j => M.vertex (w (a j))) = R := by
    rw [← comp_def (fun b => M.vertex (w b)) a, ← Finset.image_image, haimg]
  have hlR : P.label R = some ⟨2, x⟩ := h.label_image t ht
  have hta : ({a 0, a 1, a 2} : Finset _) = t := by
    rw [← haimg]
    ext i
    simp [Fin.exists_fin_succ, eq_comm]
  have htri : T₀.IsTriangle (a 0) (a 1) (a 2) :=
    ⟨hainj.ne (by decide), hainj.ne (by decide), hainj.ne (by decide), hta.symm ▸ ht⟩
  set m := T₀.triangleMap (a 0) (a 1) (a 2) !₂[1 / 3, 1 / 3]
  set ym := T₀.toHomeomorph.symm m
  have hym : ∀ b, (ym : Fin T₀.numVertices → ℝ) b = if b ∈ t then 1 / 3 else 0 := fun b => by
    show T₀.coord m b = _
    rw [TriangulationB.coord_triangleMap htri TriangulationB.mem_cornerTriangle_third]
    obtain ⟨e0, e1, e2, eo⟩ := TriangulationB.trianglePoint_apply htri !₂[1 / 3, 1 / 3]
    split_ifs with hb
    · rw [← hta] at hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · rw [e0]; norm_num
      · rw [e1]; norm_num
      · rw [e2]; norm_num
    · exact eo b (by rwa [hta])
  obtain ⟨qm, hqm, hqmv, hqm0, hqmx⟩ := exists_point_over h ym
  rw [show T₀.toHomeomorph ym = m from T₀.toHomeomorph.apply_symm_apply m] at hqm
  have hqma : ∀ j, qm.1 (M.vertex (w (a j))) = 1 / 3 := fun j => by
    rw [hqmv, hym, if_pos (hat j)]
  have hqmR : P.support qm.1 = R := by
    ext q
    rw [← ne_zero_iff_mem_support, Finset.mem_image]
    constructor
    · intro hq
      obtain ⟨b, rfl⟩ : ∃ b, M.vertex (w b) = q := by
        by_contra! hno
        exact hq (hqm0 q hno)
      exact ⟨b, by_contra fun hb => hq (by rw [hqmv, hym, if_neg hb]), rfl⟩
    · rintro ⟨b, hb, rfl⟩
      rw [hqmv, hym, if_pos hb]
      norm_num
  -- both sides of the middle
  obtain ⟨v, hv, y, la, lb, ⟨Mo⟩⟩ := exists_isWallVertex_of_isBulk hD hS hS' hM hqmx
  obtain rfl : x = y := by
    rcases Mo.labelAt_coord qm hv with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [hqmx] at e <;> simp at e
    exact e
  have hvR : v ∈ R := hqmR ▸ (ne_zero_iff_mem_support qm v).1 hv.ne'
  obtain ⟨φ, hsrc, hφ⟩ := Mo.exists_chart (half_pos hv)
  have hside : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ᶠ q in 𝓝 qm,
      bordismSpace M q ∉ W₁.support ∧ (bordismSpace M q ∈ W₁.front ↔ σ = 1) ∧
        (bordismSpace M q ∈ W₂.front ↔ σ = 1) := by
    intro σ hσ
    have hnb : ∀ᶠ q in 𝓝 qm, R ⊆ P.support q.1 ∧ 0 < q.1 v ∧
        (q ∈ frontSet P ↔ 0 < Mo.height q) :=
      Eventually.and (hqmR ▸ eventually_support_subset qm) (Eventually.and
        ((isOpen_star v).mem_nhds hv) (Mo.eventually_mem_frontSet_iff zero_le_one hv hqmx))
    obtain ⟨q₁, ⟨⟨hsub₁, hq₁v, -⟩, hq₁φ⟩, hq₁σ⟩ := exists_side_near (φ := φ) (g := Mo.height)
      (fun q _ => by rw [hφ]; rfl) (by rw [hsrc]; exact half_lt_self hv)
      ((Mo.height_eq_zero_iff hv).2 hqmx) hnb σ hσ
    obtain ⟨z₃, hz₃⟩ : ∃ z₃, P.labelAt q₁ = some ⟨3, z₃⟩ := by
      rcases Mo.labelAt_coord q₁ hq₁v with ⟨e, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
      · exact absurd hq₁σ (by rw [WallModel.height, e, mul_zero]; exact lt_irrefl _)
      · exact ⟨_, e⟩
      · exact ⟨_, e⟩
    obtain ⟨d, hdR, hd₁⟩ := WallModel.exists_eq_insert hqmx (by rw [hqmR, hRc])
      (hqmR.symm ▸ hsub₁) hz₃
    rw [hqmR] at hdR hd₁
    have hzl : P.label (insert d R) = some ⟨3, z₃⟩ := hd₁ ▸ hz₃
    have hiff : sideSign P R d = 1 ↔ σ = 1 := by
      have h1 := Mo.coord_pos_iff hvR hlR (by rw [hRc]) zero_le_one hdR hzl hd₁
      rw [pow_zero] at h1
      rw [← h1]
      rcases hσ with rfl | rfl
      · exact iff_of_true (by simpa [WallModel.height] using hq₁σ) rfl
      · exact iff_of_false (fun h' => by
          have : 0 < Mo.height q₁ := h'
          linarith) (by norm_num)
    refine ((frequently_side (A := A) h hε hinj hmono (haimg.symm ▸ ht) hqma (hRa ▸ hdR)
      (hRa ▸ hzl)).and_eventually hnb).mono ?_
    rintro q ⟨⟨hqs, hq₂⟩, -, hqv, hqf⟩
    rw [hRa] at hqs hq₂
    have hlab : P.labelAt q = some ⟨3, z₃⟩ := by rw [labelAt, hqs, hzl]
    refine ⟨fun ⟨y, B, hy, _⟩ => ?_, ?_, hq₂.trans hiff⟩
    · rw [Homeomorph.symm_apply_apply, hlab] at hy
      simp at hy
    · show (bordismSpace M).symm _ ∈ frontSet P ↔ _
      rw [Homeomorph.symm_apply_apply, hqf, ← hiff, WallModel.height,
        Mo.coord_pos_iff hvR hlR (by rw [hRc]) zero_le_one hdR hzl hqs, pow_zero]
  have hmidev : ∀ᶠ y in 𝓝 (Φ (m, 0)), y ∈ W₂.front ↔ y ∈ W₁.front := by
    rw [← hqm]
    have hfreq : ∀ {Q : M.toExtendedBordismB.toBordismB.carrier → Prop},
        (∃ᶠ q in 𝓝 qm, Q (bordismSpace M q)) → ∃ᶠ y in 𝓝 (bordismSpace M qm), Q y := fun hQ =>
      ((bordismSpace M).continuous.tendsto qm).frequently hQ
    refine eventually_mem_front_of_sides hW₁ hW₂ hsupp hoff₁
      (fun y hy => hoff₂ y (hsupp.symm ▸ hy)) ⟨?_, mem_univ _⟩
      (hfreq ((hside 1 (.inl rfl)).mono fun q hq => ⟨hq.1, hq.2.1.2 rfl, hq.2.2.2 rfl⟩))
      (hfreq ((hside (-1) (.inr rfl)).mono fun q hq => ⟨hq.1, fun h' => ?_, fun h' => ?_⟩))
    · exact ⟨_, A, by rw [Homeomorph.symm_apply_apply]; exact hqmx, hA⟩
    · norm_num at hq
      exact hq.2.1 h'
    · norm_num at hq
      exact hq.2.2 h'
  -- along the segment to the point
  set y₁ := T₀.toHomeomorph.symm p
  have hseg : ∀ τ : Icc (0 : ℝ) 1, (fun b => (1 - (τ : ℝ)) * (ym : Fin T₀.numVertices → ℝ) b +
      (τ : ℝ) * (y₁ : Fin T₀.numVertices → ℝ) b) ∈ ⋃ s ∈ T₀.faces, closedFace s := fun τ => by
    obtain ⟨s, -, hys⟩ := mem_iUnion₂.1 ym.2
    refine mem_biUnion ht ⟨?_, fun b hb => by simp only [hym, if_neg hb, hyt.2 b hb]; ring⟩
    exact (convex_stdSimplex ℝ (Fin T₀.numVertices)) hys.1 hyt.1 (sub_nonneg.2 τ.2.2) τ.2.1
      (sub_add_cancel _ _)
  set γ : ℝ → M.toExtendedBordismB.toBordismB.carrier := fun τ =>
    Φ (T₀.toHomeomorph ⟨_, hseg (projIcc 0 1 zero_le_one τ)⟩, 0) with hγdef
  have hγ : Continuous γ := by
    refine h.thickening.1.continuous.comp (Continuous.prodMk ?_ continuous_const)
    refine T₀.toHomeomorph.continuous.comp (Continuous.subtype_mk (continuous_pi fun b => ?_) _)
    have : Continuous fun τ : ℝ => ((projIcc 0 1 zero_le_one τ : Icc (0 : ℝ) 1) : ℝ) :=
      continuous_subtype_val.comp continuous_projIcc
    fun_prop
  have hγ0 : γ 0 = Φ (m, 0) := by
    simp only [hγdef]
    refine congrArg (fun y => Φ (y, 0)) (Eq.trans (congrArg T₀.toHomeomorph (Subtype.ext ?_))
      (T₀.toHomeomorph.apply_symm_apply m))
    funext b
    simp [ym]
  have hγ1 : γ 1 = Φ (p, 0) := by
    simp only [hγdef]
    refine congrArg (fun y => Φ (y, 0)) (Eq.trans (congrArg T₀.toHomeomorph (Subtype.ext ?_))
      (T₀.toHomeomorph.apply_symm_apply p))
    funext b
    simp [y₁]
  have hs2 : ∀ y, id y ∈ W₂.support ↔ y ∈ W₁.support := fun y => by rw [hsupp]; rfl
  have := eventually_mem_front_of_segment hW₁ hW₂ continuous_id hs2 hoff₁ hoff₂ hγ (a := 0)
    (b := 1) (fun τ _ => ⟨⟨hsupp ▸ mem_range_self _, mem_univ _⟩, mem_univ _⟩)
    (hγ0.symm ▸ hmidev) 1 ⟨zero_le_one, le_rfl⟩
  exact hγ1 ▸ this

/-- **Parametrised closed walls are a thickened middle.**  Undoing the collapse of the rooms gives
a homeomorphism of the manifold relative to the ends that preserves orientation and carries the
walls with external collars to the middle of the thickening, its front being the side of the
normal. -/
theorem exists_isCarried_thickenedMiddle (hD : HasTwoSidedWalls D) (hS : S.IsBulk r)
    (hS' : S'.IsBulk r)
    (hM : ∀ s y, M.shape.complex.label s = some y → y = ⟨2, x⟩ ∨ y = ⟨3, r⟩)
    (hΦ : IsWallParametrisation M F Φ) (hA : col x = some A) :
    ∃ ε > (0 : ℝ), InjOn Φ ((univ : Set F.carrier) ×ˢ Ioo (-ε) ε) ∧
      ∃ g : M.toExtendedBordismB.toBordismB.carrier ≃ₜ M.toExtendedBordismB.toBordismB.carrier,
        IsOrientedRelEnds g ∧ (roomPattern M col).IsCarried g (thickenedMiddle Φ ε A) := by
  have hlow := hasNoLowerStrata_of_walls hM
  obtain ⟨ε, hε, hinj, hloc⟩ := exists_thickenedTube hΦ.1
  obtain ⟨hsupp, hfront⟩ := eventually_front_eq_middle hD hS hS' hM hΦ hA hε hinj hloc
  set K := range fun p => Φ (p, (0 : ℝ))
  obtain ⟨g, hgi, hgo, hgp, hgK, hgev⟩ :=
    exists_homeomorph_endCollapse M.toExtendedBordismB.toBordismB (K := K)
    (isCompact_range (hΦ.1.1.continuous.comp (Continuous.prodMk_left 0))).isClosed
    fun z ⟨p, hp⟩ => hp ▸ thickening_mem_interior hΦ.1 p
  -- the collared and the plain complex have the same walls in the manifold
  have hlab : ∀ z, z ∈ (cobordismPattern M col).support ↔ z ∈ K := fun z => by
    rw [show K = _ from hsupp, mem_support_complexPattern]
    exact exists_congr fun y => exists_congr fun B => by rw [labelAt_collaredSpace]
  have hplain : ∀ z ∈ (cobordismPattern M col).support,
      ∀ᶠ y in 𝓝 z, y ∈ (thickenedMiddle Φ ε A).front ↔ y ∈ (cobordismPattern M col).front := by
    intro z hz
    have hint : ∀ u ∈ (cobordismPattern M col).support,
        u ∈ (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier := fun u hu => by
      obtain ⟨p, rfl⟩ := (hlab u).1 hu
      exact thickening_mem_interior hΦ.1 p
    have hc := isCarried_complexPattern (h := collaredSpace M) (h' := bordismSpace M) (col := col)
      zero_le_one (collarIso M) (Homeomorph.refl _) (fun _ => rfl)
      (fun u hu => exists_isWallVertex_interior hD hlow hu (hint u hu))
      (fun u ⟨y, B, hy, _⟩ => exists_isWallVertex_of_isBulk hD hS hS' hM hy)
    filter_upwards [eventually_mem_front_cobordismPattern hD hlow hz (hint z hz),
      hc.mem_front_iff z hz, hfront z ((hc.mem_support_iff z).2 hz)] with y h1 h2 h3
    exact h3.trans (h2.trans h1.symm)
  refine ⟨ε, hε, hinj, g, ⟨hgi, hgo, hgp⟩, fun z => ?_, fun z hz => ?_, fun z => ?_⟩
  · refine ⟨fun h => (hlab _).2 (hgK z h), fun h => ?_⟩
    have hK := (hlab _).1 (show endCollapse M.toExtendedBordismB.toBordismB z ∈
      (cobordismPattern M col).support from h)
    exact ((hgev z hK).self_of_nhds).symm ▸ hK
  · have hz' : endCollapse M.toExtendedBordismB.toBordismB z ∈ (cobordismPattern M col).support :=
      hz
    filter_upwards [hgev z ((hlab _).1 hz'),
      (continuous_endCollapse M.toExtendedBordismB.toBordismB).continuousAt.eventually
        (hplain _ hz')] with y h1 h2
    rw [h1]
    exact h2
  · obtain ⟨y, B, hy, hB⟩ := z.2
    show A = _
    have hy' : M.shape.complex.labelAt ((bordismSpace M).symm
        (endCollapse M.toExtendedBordismB.toBordismB z.1)) = some ⟨2, y⟩ :=
      (labelAt_collaredSpace M _).symm.trans hy
    obtain rfl := eq_of_label_wall hM hy'
    exact Option.some_inj.1
      (hA.symm.trans (colour_complexPattern (h := collaredSpace M) ⟨_, z.2⟩ hy))

end FieldTheoryResults.RTDefect

end
