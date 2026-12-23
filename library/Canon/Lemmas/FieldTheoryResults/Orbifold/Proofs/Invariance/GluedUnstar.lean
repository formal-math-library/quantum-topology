/-
Stars of glued systems with weights, read in both directions.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Unstar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.FreeUnstar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedMove
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.StarValue

/-!
# Stars of tetrahedra in glued systems

The subdivision of a tetrahedron at its centre adds one inner vertex, whose weight `φ²` takes up
the factor of the map, so it keeps the value of a glued system, and its free faces.  Four tetrahedra around a centre
give way to one with the totals of their exponents: its subdivision is the system itself, and a
glued system has one value.

## Main results

* `FieldTheoryResults.Orbifold.IsGluedValue.eq`: a glued system has one value.
* `FieldTheoryResults.Orbifold.HasSmoothEnds.of_faces`: smooth ends pass to equal free faces.
* `FieldTheoryResults.Orbifold.exists_starMove_glued`: the subdivision keeps the value.
* `FieldTheoryResults.Orbifold.hasMove_singleton`, `FieldTheoryResults.Orbifold.hasMove_unstar`: the moves.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem
open DefectTQFT.ModelBall (point toCentre)
open scoped Manifold ContDiff Topology

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-! ### The sides of a star -/

section Sides

variable {W : Type} [TopologicalSpace W] {B : Set W} {T T' : TetraSystem W B}

/-- The inside of a tetrahedron. -/
def openTetra : Set (stdSimplex ℝ (Fin 4)) :=
  {z | ∀ j, z j ≠ 0}

/-- The coordinates of the five facets around the centre of a tetrahedron. -/
abbrev centredCoord (p : Fin 5) (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  toCentre (point p y)

/-- A point inside a tetrahedron lies in no other and once in it. -/
theorem eq_of_cell_eq_openTetra {t₀ t : Fin T.card} {z y : stdSimplex ℝ (Fin 4)}
    (hz : z ∈ openTetra) (e : T.cell t y = T.cell t₀ z) : t = t₀ ∧ y = z := by
  rcases T.cell_injective t₀ t z y
      (by simp [Finset.filter_eq_empty_iff.2 fun j _ => hz j]) e.symm with h | ⟨j, -, -, hj, -⟩
  · exact ⟨h.1.symm, h.2.symm⟩
  · exact absurd hj (hz j)

/-- The middle of an edge is inside exactly when it ends at the centre. -/
theorem centredCoord_middle_mem_iff {p a b : Fin 5} (ha : a ≠ p) (hb : b ≠ p) (hab : a ≠ b) :
    centredCoord p (edgeMiddle (place p a) (place p b)) ∈ openTetra ↔ a = 4 ∨ b = 4 := by
  rw [openTetra, Set.mem_ofPred_eq, centredCoord, ModelBall.point_edgeMiddle ha hb]
  exact SurgeryHQFT.toCentre_edgeMiddle_pos_iff hab

/-- **A tetrahedron is the side `{4}`** of the five facets around its centre. -/
theorem isPlainSide_tetra (old : Fin 5 → Fin T.card) :
    IsPlainSide centredCoord (T.cell (old 4)) openTetra T {4} old := by
  refine ⟨fun p hp y => ?_, fun _ _ _ _ _ _ => rfl, fun p q y y' e => congrArg toCentre e,
    fun p hp q hq y y' e => ?_, fun p hp a b ha hb hab => ?_,
    fun z z' hz e => (eq_of_cell_eq_openTetra hz e.symm).2.symm,
    fun z hz t ht y e => ht ⟨4, by simp, (eq_of_cell_eq_openTetra hz e).1.symm⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hp
    rw [centredCoord, ModelBall.toCentre_point_last]
  · obtain rfl := Finset.mem_singleton.1 hp
    obtain rfl := Finset.mem_singleton.1 hq
    rw [centredCoord, centredCoord, ModelBall.toCentre_point_last,
      ModelBall.toCentre_point_last] at e
    rw [e]
  · obtain rfl := Finset.mem_singleton.1 hp
    rw [centredCoord_middle_mem_iff ha hb hab]
    refine iff_of_false (by tauto) fun hsub => ?_
    exact absurd ((Finset.card_le_card hsub).trans Finset.card_le_two) (by decide)

/-- **Four tetrahedra around the centre of one are the side `{4}ᶜ`**, if the others are other
tetrahedra of the system of the one. -/
theorem isPlainSide_centred (t₀ : Fin T.card) {cells : Fin 5 → Fin T'.card}
    (hcell : ∀ p ∈ ({4} : Finset (Fin 5))ᶜ, ∀ y,
      T'.cell (cells p) y = T.cell t₀ (centredCoord p y))
    (hout : ∀ t, t ∉ cells '' ↑({4} : Finset (Fin 5))ᶜ → ∃ s, s ≠ t₀ ∧ T'.cell t = T.cell s) :
    IsPlainSide centredCoord (T.cell t₀) openTetra T' {4}ᶜ cells := by
  refine ⟨hcell, fun _ _ _ _ _ _ => rfl, fun p q y y' e => congrArg toCentre e,
    fun p hp q hq y y' e => ?_, fun p hp a b ha hb hab => ?_,
    fun z z' hz e => (eq_of_cell_eq_openTetra hz e.symm).2.symm, fun z hz t ht y e => ?_⟩
  · have hcast : ∀ q : Fin 5, q ≠ 4 → ∃ i : Fin 4, i.castSucc = q := by decide
    obtain ⟨i, rfl⟩ := hcast p (by simpa using hp)
    obtain ⟨j, rfl⟩ := hcast q (by simpa using hq)
    exact ModelBall.toCentre_injective_of_eq_zero ⟨i, ModelBall.point_apply_self _ _⟩
      ⟨j, ModelBall.point_apply_self _ _⟩ e
  · rw [centredCoord_middle_mem_iff ha hb hab, compl_compl, Finset.singleton_subset_iff]
    simp [eq_comm]
  · obtain ⟨s, hs, hts⟩ := hout t ht
    exact hs (eq_of_cell_eq_openTetra hz ((DFunLike.congr_fun hts y).symm.trans e)).1

variable {old : Fin 5 → Fin T.card} {new : Fin 5 → Fin T'.card}
  {outside : Fin T.card → Fin T'.card}

/-- The centre is inside. -/
theorem toCentre_vertex_mem_openTetra :
    toCentre (stdSimplex.vertex (S := ℝ) (4 : Fin 5)) ∈ openTetra := fun j => by
  rw [ModelBall.toCentre_apply, stdSimplex.vertex_coe]
  simp [show j.castSucc ≠ (4 : Fin 5) from Fin.castSucc_ne_last j,
    show Fin.last 4 = (4 : Fin 5) from rfl]

/-- The inside of a tetrahedron is off the part for free faces. -/
theorem notMem_boundary_of_open (t₀ : Fin T.card) {z : stdSimplex ℝ (Fin 4)}
    (hz : z ∈ openTetra) : T.cell t₀ z ∉ B := fun hb => by
  obtain ⟨j, hj, -⟩ :=
    (T.mem_boundary _ _ (by simp [Finset.filter_eq_empty_iff.2 fun j _ => hz j])).1 hb
  exact hz j hj

/-- A centre is no vertex. -/
theorem centre_notMem_vertexPoints (t₀ : Fin T.card) :
    T.cell t₀ (toCentre (stdSimplex.vertex 4)) ∉ vertexPoints T := by
  have hz := toCentre_vertex_mem_openTetra
  intro h
  obtain ⟨t, a, e⟩ := mem_vertexPoints.1 h
  obtain ⟨-, ha⟩ := eq_of_cell_eq_openTetra hz e
  obtain ⟨j, hj⟩ := exists_ne a
  refine hz j ?_
  rw [← ha, stdSimplex.vertex_coe]
  exact Pi.single_eq_of_ne hj _

/-- **The subdivision adds the centre to the vertices.** -/
theorem vertexPoints_star [DecidableEq W]
    (h : IsReplacement centredCoord (T.cell (old 4)) T T' {4} old new outside) :
    vertexPoints T' = insert (T.cell (old 4) (toCentre (stdSimplex.vertex 4))) (vertexPoints T) := by
  have hvert : ∀ {q a : Fin 5}, q ≠ 4 → a ≠ q →
      T'.cell (new q) (stdSimplex.vertex (place q a)) =
        T.cell (old 4) (toCentre (stdSimplex.vertex a)) := fun {q a} hq haq => by
    rw [h.cell_new q (by simpa using hq), centredCoord, ModelBall.point, stdSimplex.map_vertex,
      succAbove_place haq]
  have hlast : ∀ i : Fin 4,
      toCentre (stdSimplex.vertex (S := ℝ) i.castSucc) = stdSimplex.vertex i := fun i => by
    conv_rhs => rw [← ModelBall.toCentre_point_last (stdSimplex.vertex i)]
    rw [ModelBall.point, stdSimplex.map_vertex, show (4 : Fin 5) = Fin.last 4 from rfl,
      Fin.succAbove_last_apply]
  ext x
  simp only [mem_vertexPoints, Finset.mem_insert]
  constructor
  · rintro ⟨t, i, rfl⟩
    by_cases ht : t ∈ new '' ↑({4} : Finset (Fin 5))ᶜ
    · obtain ⟨q, hq, rfl⟩ := ht
      obtain ⟨a, ha, rfl⟩ : ∃ a, a ≠ q ∧ place q a = i :=
        ⟨_, Fin.succAbove_ne q i, place_succAbove q i⟩
      rw [hvert (by simpa using hq) ha]
      induction a using Fin.lastCases with
      | last => exact Or.inl rfl
      | cast a => exact Or.inr ⟨old 4, a, by rw [hlast]⟩
    · obtain ⟨t₀, ht₀, rfl⟩ := h.bijOn_outside.surjOn ht
      exact Or.inr ⟨t₀, i, by rw [h.cell_outside t₀ ht₀]⟩
  · rintro (rfl | ⟨t, i, rfl⟩)
    · exact ⟨new 0, place 0 4, hvert (by decide) (by decide)⟩
    · by_cases ht : t ∈ old '' ↑({4} : Finset (Fin 5))
      · obtain ⟨p, hp, rfl⟩ := ht
        obtain rfl : p = 4 := by simpa using hp
        obtain ⟨q, hq₁, hq₂⟩ : ∃ q : Fin 5, q ≠ 4 ∧ i.castSucc ≠ q := by
          revert i
          decide
        exact ⟨new q, place q i.castSucc, by rw [hvert hq₁ hq₂, hlast]⟩
      · exact ⟨outside t, i, by rw [h.cell_outside t ht]⟩

end Sides

/-! ### Values -/

section Value

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D₀ : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ D₀} {S S' : DecoratedSurface C}
  {V : BordismB S.surface S'.surface} {n : ℤ}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {g : Z.obj S ⟶ Z.obj S'}

/-- **A glued system has one value.** -/
theorem IsGluedValue.eq (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ) {g' : Z.obj S ⟶ Z.obj S'}
    (h : IsGluedValue D Z n T g) (h' : IsGluedValue D Z n T g') : g = g' := by
  obtain ⟨-, hglue, w, hw, -, f, hf, rfl⟩ := h
  obtain ⟨-, -, w', hw', -, f', hf', rfl⟩ := h'
  rw [(isGraphMap_datumData_of_isCentreWeighting D hθ hD Z hglue hw hw' hf).eq Z.isGraphTQFT.1 hf']

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C] in
/-- **Smooth ends pass to a system with the same free faces**, leaving or entering alike. -/
theorem HasSmoothEnds.of_faces {X : C}
    {R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    {f : Fin T.card → (X ⊗ X ⟶ X ⊗ X)} {f' : Fin R.card → (X ⊗ X ⟶ X ⊗ X)}
    (hto : ∀ b, R.mate b = none → ∃ a, T.mate a = none ∧ T.outgoing a = R.outgoing b ∧
      faceMapping T a = faceMapping R b) (hfrom : freeFaces T ⊆ freeFaces R)
    (h : HasSmoothEnds (constData (T := T) X f)) : HasSmoothEnds (constData (T := R) X f') := by
  have germ : ∀ {a b}, faceMapping T a = faceMapping R b →
      (fun z : ℝ × ℝ => T.chart a.1 (inward a.2 z.1 z.2 0)) =ᶠ[𝓝 0]
        fun z => R.chart b.1 (inward b.2 z.1 z.2 0) := fun {a b} e => by
    filter_upwards [eventually_abs_lt (show (0 : ℝ) < 1 / 6 by norm_num)] with z hz
    rw [T.chart_inward_face a hz.1 hz.2, R.chart_inward_face b hz.1 hz.2]
    exact congrFun e _
  refine ⟨fun b hb => ?_, h.marksMatch.of_germs (fun b hb => ?_) fun a ha => ?_⟩
  · obtain ⟨a, ha, -, e⟩ := hto b hb
    rcases h.free_smooth a ha with ⟨g, h₁, h₂, h₃⟩ | ⟨g, h₁, h₂, h₃⟩
    · exact Or.inl ⟨g, h₁, h₂, (germ e).symm.trans h₃⟩
    · exact Or.inr ⟨g, h₁, h₂, (germ e).symm.trans h₃⟩
  · obtain ⟨a, ha, ho, e⟩ := hto b hb
    exact ⟨a, ha, rfl, ho, germ e⟩
  · obtain ⟨b, hb, e⟩ := hfrom ⟨a, ha, rfl⟩
    exact ⟨b, hb, germ e.symm⟩

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C] in
/-- Smooth ends are read off the tetrahedra and signs. -/
theorem HasSmoothEnds.of_isReindex {X : C}
    {R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    {σ : Fin T.card ≃ Fin R.card} (hre : IsReindex T R σ)
    {f : Fin T.card → (X ⊗ X ⟶ X ⊗ X)} {f' : Fin R.card → (X ⊗ X ⟶ X ⊗ X)}
    (h : HasSmoothEnds (constData (T := T) X f)) : HasSmoothEnds (constData (T := R) X f') := by
  have he : ∀ a, faceMapping T a = faceMapping R (σ a.1, a.2) := fun a =>
    funext fun _ => (DFunLike.congr_fun (hre a.1).1 _).symm
  refine h.of_faces (fun b hb => ?_) ?_
  · obtain ⟨a, rfl⟩ : ∃ a, (σ a.1, a.2) = b := ⟨(σ.symm b.1, b.2), by simp⟩
    exact ⟨a, mate_eq_none_of_faceMapping_eq (he a).symm hb, (hre.outgoing a).symm, he a⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, mate_eq_none_of_faceMapping_eq (he a) ha, (he a).symm⟩

omit [IsAlgClosed k] in
/-- Systems with the same tetrahedra and signs, counted in two orders, have the same values. -/
theorem IsGluedValue.of_isReindex
    {R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    {σ : Fin T.card ≃ Fin R.card} (hre : IsReindex T R σ) (hor : R.IsOriented V.orientation)
    (hglue : R.IsGlued) (h : IsGluedValue D Z n T g) : IsGluedValue D Z n R g := by
  classical
  obtain ⟨-, -, w, hw, hd, f, hf, rfl⟩ := h
  have hcentre : ∀ t a b, R.edgeCentre (σ t) a b = T.edgeCentre t a b := fun t a b => by
    rw [edgeCentre, edgeCentre, (hre t).1]
  have hshare : ∀ x, centreShare R (w ∘ σ.symm) x = centreShare T w x := fun x => by
    rw [centreShare, ← σ.sum_comp]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c _ => ?_
    rw [comp_apply, σ.symm_apply_apply, hcentre]
  have hmem : ∀ x, x ∈ R.edgeCentres → x ∈ T.edgeCentres := fun x hx => by
    obtain ⟨t, a, b, hab, rfl⟩ := R.mem_edgeCentres.1 hx
    obtain ⟨t, rfl⟩ := σ.surjective t
    exact T.mem_edgeCentres.2 ⟨t, a, b, hab, (hcentre t a b).symm⟩
  have hvert : vertexPoints R = vertexPoints T := by
    ext x
    simp only [mem_vertexPoints]
    constructor
    · rintro ⟨t, a, rfl⟩
      obtain ⟨t, rfl⟩ := σ.surjective t
      exact ⟨t, a, by rw [(hre t).1]⟩
    · rintro ⟨t, a, rfl⟩
      exact ⟨σ t, a, by rw [(hre t).1]⟩
  refine ⟨hor, hglue, w ∘ σ.symm, fun x hx => (hshare x).trans (hw x (hmem x hx)),
    hd.of_isReindex hre, f, hre.isGraphMap (fun _ => rfl) (fun t => ?_) hf, ?_⟩
  · show Arrow.mk (datumCoupon D (R.positive (σ t)) (w (σ.symm (σ t)))) =
      Arrow.mk (datumCoupon D (T.positive t) (w t))
    rw [σ.symm_apply_apply, (hre t).2]
  · rw [systemFactor, systemFactor, hvert]

/-- **The subdivision of a tetrahedron keeps the value of a glued system.** -/
theorem exists_starMove_glued (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ)
    (hpillow : ∀ σ, HasWeightedPillow D hθ.1.2 σ)
    (hball : ∀ σ, HasWeightedBall D hθ.1.2 σ {1, 4}) (old : Fin 5 → Fin T.card)
    (hT : IsGluedValue D Z n T g) :
    ∃ (T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)) (new : Fin 5 → Fin T'.card)
      (outside : Fin T.card → Fin T'.card),
      IsReplacement centredCoord (T.cell (old 4)) T T' {4} old new outside ∧
      (∀ i : Fin 4, T'.positive (new i.castSucc) =
        xor (T.positive (old 4)) (decide (Even (i : ℕ)))) ∧
      (∀ t, t ≠ old 4 → T'.positive (outside t) = T.positive t) ∧
      IsGluedValue D Z n T' g := by
  classical
  obtain ⟨hor, hglue, w, hw, hd, f, hf, rfl⟩ := hT
  set t₀ := old 4 with ht₀
  obtain ⟨T', f', star, other, m, hcover, hdisj, hcs, hps, hco, hpo, hm₄, hbal, hfs, hfo, hor',
    hends, hmaps⟩ := exists_starTetra (hθ := hθ) Z hD hpillow hball hor w t₀
  let new : Fin 5 → Fin T'.card := fun q => star (Fin.lastCases (0 : Fin 4) id q)
  have hnew : ∀ i : Fin 4, new i.castSucc = star i := fun i => by simp [new]
  let outside : Fin T.card → Fin T'.card := fun t => if h : t = t₀ then star 0 else other ⟨t, h⟩
  have hout : ∀ t (h : t ≠ t₀), outside t = other ⟨t, h⟩ := fun t h => by simp [outside, h]
  have himg : old '' ↑({4} : Finset (Fin 5)) = {t₀} := by simp [ht₀]
  have hcast : ∀ q : Fin 5, q ≠ 4 → ∃ i : Fin 4, i.castSucc = q := by decide
  have himg' : new '' ↑({4} : Finset (Fin 5))ᶜ = range star := by
    ext t
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, rfl⟩ := hcast q (by simpa using hq)
      exact ⟨i, (hnew i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.castSucc, by simpa using Fin.castSucc_ne_last i, hnew i⟩
  have hnewcell : ∀ q ∉ ({4} : Finset (Fin 5)), ∀ y,
      T'.cell (new q) y = T.cell t₀ (centredCoord q y) := fun q hq y => by
    obtain ⟨i, rfl⟩ := hcast q (by simpa using hq)
    rw [hnew, hcs]
  have hside' : IsPlainSide centredCoord (T.cell t₀) openTetra T' {4}ᶜ new :=
    isPlainSide_centred t₀ (fun q hq => hnewcell q (Finset.mem_compl.1 hq)) fun t ht => by
      obtain ⟨s, rfl⟩ := (hcover t).resolve_left (himg' ▸ ht)
      exact ⟨s.1, s.2, hco s⟩
  have hrep : IsReplacement centredCoord (T.cell t₀) T T' {4} old new outside := by
    refine ⟨(isPlainSide_tetra old).cell_eq, hnewcell, fun p q y y' e => congrArg toCentre e,
      fun p hp q hq => hside'.point_eq p (Finset.mem_compl.2 hp) q (Finset.mem_compl.2 hq),
      fun p hp y => ?_, fun q hq y => ?_, fun t ht => ?_, ?_, ?_⟩
    · obtain rfl := Finset.mem_singleton.1 hp
      obtain ⟨j, z, hz⟩ := ModelBall.exists_point_toCentre y
      exact ⟨j.castSucc, by simpa using Fin.castSucc_ne_last j, z,
        hz.trans (ModelBall.toCentre_point_last y).symm⟩
    · exact ⟨4, Finset.mem_singleton_self 4, centredCoord q y, ModelBall.toCentre_point_last _⟩
    · rw [himg, Set.mem_singleton_iff] at ht
      rw [hout t ht, hco]
    · intro q hq q' hq' e
      obtain ⟨i, rfl⟩ := hcast q (by simpa using hq)
      obtain ⟨j, rfl⟩ := hcast q' (by simpa using hq')
      rw [hnew, hnew] at e
      rw [star.injective e]
    · rw [himg, himg']
      refine ⟨fun t ht ⟨i, hi⟩ => ?_, fun t ht t' ht' e => ?_, fun t ht => ?_⟩
      · rw [hout t ht] at hi
        exact hdisj i _ hi
      · rw [hout t ht, hout t' ht'] at e
        exact congrArg Subtype.val (other.injective e)
      · obtain ⟨s, rfl⟩ := (hcover t).resolve_left ht
        exact ⟨s.1, s.2, hout s.1 s.2⟩
  have hinj : InjOn old ({4} : Finset (Fin 5)) := by simp
  have hglue' : T'.IsGlued := hrep.isGlued ⟨hinj, fun p hp q hq hpq =>
    absurd ((Finset.mem_singleton.1 hp).trans (Finset.mem_singleton.1 hq).symm) hpq⟩ hglue
  let w' : Fin T'.card → Fin 4 → Fin 4 → ℕ := fun t =>
    if ht : t ∈ range star then m ht.choose.castSucc
    else w ((hcover t).resolve_left ht).choose
  have hw's : ∀ i, w' (star i) = m i.castSucc := fun i => by
    simp only [w', dif_pos (mem_range_self i)]
    rw [star.injective (mem_range_self (f := star) i).choose_spec]
  have hw'o : ∀ t, w' (other t) = w t := fun t => by
    have ht : other t ∉ range star := fun ⟨i, hi⟩ => hdisj i t hi
    simp only [w', dif_neg ht]
    rw [other.injective ((hcover _).resolve_left ht).choose_spec]
  have hwt' : IsCentreWeighting T' w' := isCentreWeighting_exchange hrep (isPlainSide_tetra old)
    hside' hinj (fun z hz => notMem_boundary_of_open t₀ hz) hbal hw
    (fun p hp => by rw [Finset.mem_singleton.1 hp, ← ht₀, hm₄])
    (fun q hq => by
      obtain ⟨i, rfl⟩ := hcast q (by simpa using hq)
      rw [hnew, hw's])
    fun t ht => by
      rw [himg, Set.mem_singleton_iff] at ht
      rw [hout t ht, hw'o]
  have hdata : constData (T := T') D.T f' = datumData D T' w' :=
    congrArg (constData D.T) <| funext fun t => by
      rcases hcover t with ⟨i, rfl⟩ | ⟨s, rfl⟩
      · rw [hfs, hw's]
      · rw [hfo, hw'o, hpo]
  rw [hdata] at hends hmaps
  have hd' := hends.2 hd
  obtain ⟨f₁, hf₁, hf'⟩ := hmaps hd n
  rw [hf₁.eq Z.isGraphTQFT.1 hf] at hf'
  refine ⟨T', new, outside, hrep, fun i => by rw [hnew]; exact hps i,
    fun t ht => by rw [hout t ht]; exact hpo _, hor', hglue', w', hwt', hd', _, hf', ?_⟩
  rw [Units.smul_def, smul_smul, systemFactor, systemFactor, vertexPoints_star hrep,
    Finset.sum_insert (centre_notMem_vertexPoints _), pointWeight,
    if_neg (notMem_boundary_of_open t₀ (toCentre_vertex_mem_openTetra)), ← Units.val_mul, pow_add, mul_right_comm,
    mul_inv_cancel, one_mul]

/-- **The subdivision of a tetrahedron moves glued systems.** -/
theorem hasMove_singleton (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ)
    (hpillow : ∀ σ, HasWeightedPillow D hθ.1.2 σ)
    (hball : ∀ σ, HasWeightedBall D hθ.1.2 σ {1, 4}) (n : ℤ) (g : Z.obj S ⟶ Z.obj S')
    (Fr : Set (stdSimplex ℝ (Fin 3) → V.carrier)) :
    HasMove (fun T => IsGluedValue (V := V) D Z n T g ∧ freeFaces T = Fr)
      ({4} : Finset (Fin 5)) := by
  rintro T old hpat ⟨hT, hFr⟩
  obtain ⟨T', new, outside, hrep, -, -, hval⟩ :=
    exists_starMove_glued hθ hD hpillow hball old hT
  exact ⟨T', new, outside, hrep.exchange, hval, (freeFaces_replacement hrep hpat).trans hFr⟩

/-- **Four tetrahedra around a centre give way to one, with the same value.** -/
theorem hasMove_unstar (hθ : TensorCat.IsModular k θ)
    (hD : D₀ ^ 2 = TensorCat.premodularDim k θ)
    (hpillow : ∀ σ, HasWeightedPillow D hθ.1.2 σ)
    (hball : ∀ σ, HasWeightedBall D hθ.1.2 σ {1, 4}) (n : ℤ) (g : Z.obj S ⟶ Z.obj S')
    (Fr : Set (stdSimplex ℝ (Fin 3) → V.carrier)) :
    HasMove (fun T => IsGluedValue (V := V) D Z n T g ∧ freeFaces T = Fr)
      ({4}ᶜ : Finset (Fin 5)) := by
  classical
  rintro T old hpat ⟨hval, hFr⟩
  obtain ⟨hor, hglue, w, hw, hd, -⟩ := id hval
  obtain ⟨T', new, outside, hrep, hpos, hsign⟩ := exists_unstarSystem hpat hglue
    fun u hu y hy => notMem_boundary_of_injOn_simplex u hu hy
  have hglue' : T'.IsGlued := hrep.isGlued hpat hglue
  have hor' : T'.IsOriented V.orientation := hrep.isOriented_unstar hpat hpos hsign hor
  have hboundary : ∀ z ∈ openTetra, T'.cell (new 4) z ∉ (𝓡∂ (2 + 1)).boundary V.carrier :=
    fun z hz => notMem_boundary_of_open (new 4) hz
  have hsideNew : IsPlainSide centredCoord (T'.cell (new 4)) openTetra T' {4}ᶜᶜ new := by
    rw [compl_compl]
    exact isPlainSide_tetra new
  have hsideOld : IsPlainSide centredCoord (T'.cell (new 4)) openTetra T {4}ᶜ old :=
    isPlainSide_centred (new 4) hrep.cell_old fun t ht =>
      ⟨outside t, fun e => hrep.bijOn_outside.mapsTo ht ⟨4, by simp, e.symm⟩,
        (hrep.cell_outside t ht).symm⟩
  -- the totals of the four on one
  obtain ⟨m₁, hm₁⟩ := exists_sideShare_eq {4}
    (fun x y => if y = 4 then 0 else sideShare (fun p => w (old p)) {4}ᶜ x y)
    fun x y hxy hsub => if_pos (by
      rcases Finset.mem_insert.1 (Finset.singleton_subset_iff.1 hsub) with h | h
      · exact absurd hxy (h ▸ (Fin.le_last y).not_gt)
      · exact (Finset.mem_singleton.1 h).symm)
  let m : Fin 5 → Fin 4 → Fin 4 → ℕ := fun p => if p = 4 then m₁ 4 else w (old p)
  have hmc : ∀ p ∈ ({4} : Finset (Fin 5))ᶜ, w (old p) = m p := fun p hp =>
    (if_neg (by simpa using hp)).symm
  have hbal : IsBalanced ({4} : Finset (Fin 5))ᶜ m := fun x y hxy => by
    have e₁ : sideShare m ({4} : Finset (Fin 5)) x y = sideShare m₁ {4} x y :=
      Finset.sum_congr rfl fun p hp => by simp [m, Finset.mem_singleton.1 hp]
    have e₂ : sideShare m ({4} : Finset (Fin 5))ᶜ x y =
        sideShare (fun p => w (old p)) {4}ᶜ x y :=
      Finset.sum_congr rfl fun p hp => congrArg (fun e => cellShare e p x y) (hmc p hp).symm
    have e₃ : innerWeight ({4} : Finset (Fin 5))ᶜ x y = 0 := if_neg fun h =>
      absurd ((Finset.card_le_card h).trans Finset.card_le_two) (by decide)
    rw [compl_compl, e₁, e₂, e₃, hm₁ x y hxy]
    by_cases hy : y = 4
    · rw [if_pos hy, innerWeight, if_pos (Finset.singleton_subset_iff.2 (by simp [hy])),
        hsideOld.sideShare_eq hpat.injOn hboundary hw hxy
          (by simp [hy])]
    · rw [if_neg hy, innerWeight, if_neg fun h => hy ?_]
      rcases Finset.mem_insert.1 (Finset.singleton_subset_iff.1 h) with h' | h'
      · exact absurd hxy (h' ▸ (Fin.le_last y).not_gt)
      · exact (Finset.mem_singleton.1 h').symm
  let w' : Fin T'.card → Fin 4 → Fin 4 → ℕ := fun t =>
    if ht : t ∈ new '' ↑({4} : Finset (Fin 5))ᶜᶜ then m₁ 4
    else w (hrep.bijOn_outside.surjOn ht).choose
  have hwt' : IsCentreWeighting T' w' := isCentreWeighting_exchange hrep hsideOld hsideNew
    hpat.injOn hboundary hbal hw hmc
    (fun q hq => by
      obtain rfl : q = 4 := by simpa using hq
      have ht : new 4 ∈ new '' ↑({4} : Finset (Fin 5))ᶜᶜ := ⟨4, by simp, rfl⟩
      simp only [w', dif_pos ht, m, if_true])
    fun t ht => by
      have ht' := hrep.bijOn_outside.mapsTo ht
      simp only [w', dif_neg (show outside t ∉ new '' ↑({4} : Finset (Fin 5))ᶜᶜ from ht')]
      have hs := (hrep.bijOn_outside.surjOn ht').choose_spec
      rw [hrep.bijOn_outside.injOn hs.1 ht hs.2]
  have hd' : HasSmoothEnds (datumData D T' w') := by
    refine hd.of_faces (fun b hb => ?_) (freeFaces_replacement hrep hpat).ge
    rcases exists_free_before hrep hb with ⟨t, ht, j, rfl, hm⟩ | ⟨p, hp, q, hq, rfl, hm⟩
    · refine ⟨_, hm, ?_, faceMapping_outside hrep ht j⟩
      simp only [TetraSystem.outgoing, hpos t ht]
    · refine ⟨_, hm, ?_, faceMapping_new hrep hp hq⟩
      induction p using Fin.lastCases with
      | last => exact absurd hp (by decide)
      | cast i =>
        obtain rfl : q = 4 := by simpa using hq
        have key : ∀ (b : Bool) (i : Fin 4),
            (xor b (decide (Even (i : ℕ))) == DualModel.isUpper (place i.castSucc 4)) =
              (b == DualModel.isUpper (place 4 i.castSucc)) := by decide
        simp only [TetraSystem.outgoing, hsign i]
        exact key _ i
  obtain ⟨f, hf⟩ := hd'.exists_isGraphMap Z.map hor' n
  have hval' : IsGluedValue D Z n T' (systemFactor D T' • f) :=
    ⟨hor', hglue', w', hwt', hd', f, hf, rfl⟩
  obtain ⟨T₂, new₂, outside₂, hrep₂, hps, hpo, hval₂⟩ :=
    exists_starMove_glued hθ hD hpillow hball new hval'
  -- the subdivision is the first system
  have hsame : ∀ t, ∃ s, T₂.cell s = T.cell t ∧ T₂.positive s = T.positive t := by
    intro t
    by_cases ht : t ∈ old '' ↑({4} : Finset (Fin 5))ᶜ
    · obtain ⟨p, hp, rfl⟩ := ht
      induction p using Fin.lastCases with
      | last => exact absurd hp (by decide)
      | cast i =>
        refine ⟨new₂ i.castSucc, ContinuousMap.ext fun y => ?_, (hps i).trans (hsign i).symm⟩
        rw [hrep₂.cell_new _ (by simpa using Fin.castSucc_ne_last i), hrep.cell_old _ hp]
    · have hne : outside t ≠ new 4 := fun e => hrep.bijOn_outside.mapsTo ht ⟨4, by simp, e.symm⟩
      refine ⟨outside₂ (outside t), ?_, (hpo _ hne).trans (hpos t ht)⟩
      rw [hrep₂.cell_outside _ (by simpa using hne), hrep.cell_outside t ht]
  choose σ hσ using hsame
  have hc : (Finset.univ.filter fun i => (centre : stdSimplex ℝ (Fin 4)) i = 0).card ≤ 1 := by
    rw [Finset.filter_false_of_mem fun i _ => ?_]
    · simp
    · show (1 : ℝ) / 4 ≠ 0
      norm_num
  have hinj : Function.Injective σ := fun t t' e => by
    rcases T.cell_injective t t' centre centre hc (by rw [← (hσ t).1, ← (hσ t').1, e]) with
      he | ⟨j, -, -, hj, -⟩
    · exact he.1
    · exact absurd hj (show (1 : ℝ) / 4 ≠ 0 by norm_num)
  have hsurj : Function.Surjective σ := fun s => by
    obtain ⟨t, y, hy⟩ := T.cell_surjective (T₂.cell s centre)
    refine ⟨t, ?_⟩
    rcases T₂.cell_injective s (σ t) centre y hc (by rw [(hσ t).1]; exact hy.symm) with
      he | ⟨j, -, -, hj, -⟩
    · exact he.1.symm
    · exact absurd hj (show (1 : ℝ) / 4 ≠ 0 by norm_num)
  let e : Fin T.card ≃ Fin T₂.card := Equiv.ofBijective σ ⟨hinj, hsurj⟩
  have hre : IsReindex T₂ T e.symm := IsReindex.symm hσ
  refine ⟨T', new, outside, hrep.exchange, ?_, (freeFaces_replacement hrep hpat).trans hFr⟩
  rwa [IsGluedValue.eq hθ hD hval (hval₂.of_isReindex hre hor hglue)]

end Value

end FieldTheoryResults.Orbifold

end
