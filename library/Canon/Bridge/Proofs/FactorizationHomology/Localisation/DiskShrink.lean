/-
Shrinks of disjoint unions of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceExtension
import Canon.FactorizationHomology.SurfaceDisks
import Canon.Lemmas.FactorizationHomology.CollarExtend
import Canon.Lemmas.FactorizationHomology.PlaneShrink
import Canon.Lemmas.FactorizationHomology.SurfaceFactor

/-!
# Shrinks of disjoint unions of planes

A disjoint union of planes is shrunk by moving each plane onto an open square: the embedding
`(x, y) ↦ (r arctan x, r arctan y)` on each of them, isotopic to the identity.  The closures
of these images are compact, they exhaust the surface, and each is the intersection of the
larger ones.  Hence the oriented surfaces with the disjoint unions of planes have enough
shrinks over any surface, for any functor on disks and isotopies.

## Main results

* `FactorizationHomology.Bridge.DiskCover`: finitely many planes that cover a surface disjointly.
* `FactorizationHomology.Bridge.exists_continuous_comp_eq`: embeddings of the planes in
  themselves glue to an embedding of their union, continuously in a parameter.
* `FactorizationHomology.Bridge.diskShrinkSystem`: the system of shrinks.
-/

universe v u w

open CategoryTheory Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open Surface

/-- Finitely many planes embedded with disjoint images that cover the surface `D`. -/
structure DiskCover (D : Surface.{w} false) where
  /-- The number of planes. -/
  card : ℕ
  /-- The embeddings of the planes. -/
  emb : Fin card → (Surface.plane.{w} false ⟶ D)
  disjoint : Pairwise (Function.onFun Disjoint fun a => range (Hom.toContinuousMap (emb a)))
  cover : ⋃ a, range (Hom.toContinuousMap (emb a)) = univ

/-- A disjoint union of planes has a cover by disjoint planes. -/
theorem nonempty_diskCover {D : Surface.{w} false} (h : D.IsDiskUnion false) :
    Nonempty (DiskCover D) := by
  obtain ⟨k, σ, φ, hσ, -, hdisj, hcover⟩ := h
  obtain rfl : σ = fun _ => ∅ := funext fun a => Finset.mem_singleton.1 (hσ a)
  exact ⟨⟨k, φ, hdisj, hcover⟩⟩

namespace DiskCover

variable {D : Surface.{w} false} (c : DiskCover D)

theorem exists_eq (x : D) : ∃ a p, Hom.toContinuousMap (c.emb a) p = x := by
  obtain ⟨a, p, hp⟩ := mem_iUnion.1 (c.cover ▸ mem_univ x)
  exact ⟨a, p, hp⟩

theorem eq_of_eq {a b : Fin c.card} {p q : Surface.plane.{w} false}
    (h : Hom.toContinuousMap (c.emb a) p = Hom.toContinuousMap (c.emb b) q) : a = b ∧ p = q := by
  by_cases hab : a = b
  · subst hab
    exact ⟨rfl, Hom.injective _ h⟩
  · exact absurd h ((c.disjoint hab).ne_of_mem (mem_range_self _) (mem_range_self _))

theorem isClosed_range (a : Fin c.card) : IsClosed (range (Hom.toContinuousMap (c.emb a))) := by
  refine ⟨?_⟩
  have : (range (Hom.toContinuousMap (c.emb a)))ᶜ =
      ⋃ b ∈ ({a}ᶜ : Set (Fin c.card)), range (Hom.toContinuousMap (c.emb b)) := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
    constructor
    · intro hx
      obtain ⟨b, p, rfl⟩ := c.exists_eq x
      exact ⟨b, fun h => hx (h ▸ mem_range_self p), mem_range_self p⟩
    · rintro ⟨b, hb, hx⟩ hx'
      exact (c.disjoint hb).ne_of_mem hx hx' rfl
  rw [this]
  exact isOpen_biUnion fun b _ => (Hom.isOpenEmbedding _).isOpen_range

end DiskCover

/-- A family of embeddings of the plane in itself, continuous in a parameter, glues to a family of
embeddings of a union of planes in itself that is continuous in the parameter. -/
theorem exists_continuous_comp_eq {D : Surface.{w} false} (c : DiskCover D) {T : Type}
    [TopologicalSpace T] (σ : C(T, Surface.plane.{w} false ⟶ Surface.plane.{w} false)) :
    ∃ Φ : C(T, D ⟶ D), ∀ a t, c.emb a ≫ Φ t = σ t ≫ c.emb a := by
  classical
  suffices H : ∀ s : Finset (Fin c.card), ∃ Φ : C(T, D ⟶ D),
      (∀ a ∈ s, ∀ t, c.emb a ≫ Φ t = σ t ≫ c.emb a) ∧
        ∀ a ∉ s, ∀ t, c.emb a ≫ Φ t = c.emb a by
    obtain ⟨Φ, h, -⟩ := H Finset.univ
    exact ⟨Φ, fun a => h a (Finset.mem_univ a)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨ContinuousMap.const T (𝟙 D), by simp, fun a _ t => Category.comp_id _⟩
  | @insert b s hb ih =>
    obtain ⟨Φ, h₁, h₂⟩ := ih
    have hZ : IsClosed (Hom.toContinuousMap (c.emb b) '' univ) := by
      rw [image_univ]
      exact c.isClosed_range b
    let G : C(T, D ⟶ D) :=
      ⟨fun t => Surface.extend (c.emb b) (σ t) univ hZ fun p hp => absurd (mem_univ p) hp,
        Surface.continuous_extend (c.emb b) σ univ hZ
          (fun _ p hp => absurd (mem_univ p) hp) σ.continuous⟩
    have hother : ∀ a, a ≠ b → ∀ t, c.emb a ≫ G t = c.emb a := fun a hab t =>
      Subtype.ext (ContinuousMap.ext fun p => Surface.extend_of_notMem (c.emb b) (σ t) univ hZ
        (fun q hq => absurd (mem_univ q) hq) fun hmem => by
        obtain ⟨q, -, hq⟩ := hmem
        exact hab (c.eq_of_eq hq).1.symm)
    refine ⟨⟨fun t => Φ t ≫ G t, (Surface.continuous_comp false D D D).comp
      (Φ.continuous.prodMk G.continuous)⟩, fun a ha t => ?_, fun a ha t => ?_⟩
    · change c.emb a ≫ Φ t ≫ G t = _
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rw [← Category.assoc, h₂ a hb t]
        exact Surface.comp_extend _ (σ t) univ hZ fun q hq => absurd (mem_univ q) hq
      · rw [← Category.assoc, h₁ a ha t, Category.assoc, hother a (fun h => hb (h ▸ ha))]
    · change c.emb a ≫ Φ t ≫ G t = _
      rw [Finset.mem_insert, not_or] at ha
      rw [← Category.assoc, h₂ a ha.2 t, hother a ha.1]

namespace DiskCover

variable {D : Surface.{w} false} (c : DiskCover D)

/-- The isotopy of the plane from the identity to its embedding onto an open square. -/
def squareIsotopy {r : ℝ} (hr : 0 < r) :
    C(unitInterval, Surface.plane.{w} false ⟶ Surface.plane.{w} false) where
  toFun t := Surface.planeProd (IncreasingMap.mix t IncreasingMap.id (IncreasingMap.arctanBox 0 hr))
    (IncreasingMap.mix t IncreasingMap.id (IncreasingMap.arctanBox 0 hr))
  continuous_toFun := Surface.continuous_planeProd _ _ (IncreasingMap.continuous_mix _ _)
    (IncreasingMap.continuous_mix _ _)

theorem squareIsotopy_zero {r : ℝ} (hr : 0 < r) : squareIsotopy.{w} hr 0 = 𝟙 _ := by
  change Surface.planeProd _ _ = _
  rw [IncreasingMap.mix_zero, Surface.planeProd_id]

theorem toPlane_squareIsotopy_one {r : ℝ} (hr : 0 < r) (p : Surface.plane.{w} false) (i : Fin 2) :
    ModelDisk.toPlane (Hom.toContinuousMap (squareIsotopy.{w} hr 1) p) i =
      r * Real.arctan (ModelDisk.toPlane p i) := by
  change ModelDisk.toPlane (Hom.toContinuousMap (Surface.planeProd _ _) p) i = _
  rw [IncreasingMap.mix_one]
  change PlaneMap.prod _ _ (ModelDisk.toPlane p) i = _
  fin_cases i <;> simp [PlaneMap.prod, IncreasingMap.arctanBox]

/-- The shrinking isotopy of a union of planes. -/
def isotopy {r : ℝ} (hr : 0 < r) : C(unitInterval, D ⟶ D) :=
  (exists_continuous_comp_eq c (squareIsotopy hr)).choose

theorem comp_isotopy {r : ℝ} (hr : 0 < r) (a : Fin c.card) (t : unitInterval) :
    c.emb a ≫ c.isotopy hr t = squareIsotopy hr t ≫ c.emb a :=
  (exists_continuous_comp_eq c (squareIsotopy hr)).choose_spec a t

theorem isotopy_apply {r : ℝ} (hr : 0 < r) (a : Fin c.card) (t : unitInterval)
    (p : Surface.plane.{w} false) :
    Hom.toContinuousMap (c.isotopy hr t) (Hom.toContinuousMap (c.emb a) p) =
      Hom.toContinuousMap (c.emb a) (Hom.toContinuousMap (squareIsotopy hr t) p) := by
  have := congrArg (fun f => Hom.toContinuousMap f p) (c.comp_isotopy hr a t)
  simp only [Hom.toContinuousMap_comp, ContinuousMap.comp_apply] at this
  exact this

theorem isotopy_zero {r : ℝ} (hr : 0 < r) : c.isotopy hr 0 = 𝟙 D := by
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  obtain ⟨a, p, rfl⟩ := c.exists_eq x
  exact (c.isotopy_apply hr a 0 p).trans (by rw [squareIsotopy_zero]; rfl)

/-- The shrink of a union of planes onto open squares. -/
def shrinkHom {r : ℝ} (hr : 0 < r) : D ⟶ D :=
  c.isotopy hr 1

/-- The path from the identity to a shrink. -/
def shrinkPath {r : ℝ} (hr : 0 < r) : Path (𝟙 D) (c.shrinkHom hr) where
  toFun := c.isotopy hr
  source' := c.isotopy_zero hr
  target' := rfl

/-- The closed squares of half width `ρ`, in a union of planes. -/
def squares (ρ : ℝ) : Set D :=
  ⋃ a, Hom.toContinuousMap (c.emb a) '' {p | ∀ i, |ModelDisk.toPlane p i| ≤ ρ}

theorem mem_squares {ρ : ℝ} {a : Fin c.card} {p : Surface.plane.{w} false} :
    Hom.toContinuousMap (c.emb a) p ∈ c.squares ρ ↔ ∀ i, |ModelDisk.toPlane p i| ≤ ρ := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨a, p, h, rfl⟩⟩
  obtain ⟨b, q, hq, hqp⟩ := mem_iUnion.1 h
  obtain ⟨-, rfl⟩ := c.eq_of_eq hqp
  exact hq

theorem squares_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') : c.squares ρ ⊆ c.squares ρ' := fun x hx => by
  obtain ⟨a, p, rfl⟩ := c.exists_eq x
  exact c.mem_squares.2 fun i => (c.mem_squares.1 hx i).trans h

theorem isCompact_squares (ρ : ℝ) : IsCompact (c.squares ρ) := by
  refine isCompact_iUnion fun a => IsCompact.image ?_ (Hom.toContinuousMap (c.emb a)).continuous
  have hY : IsCompact {y : EuclideanSpace ℝ (Fin 2) | ∀ i, |y i| ≤ ρ} := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * |ρ|)).of_isClosed_subset
      ?_ fun y hy => ?_
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 2) => |y i|)
          continuous_const
    · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sqrt_le_left (by positivity)]
      have h0 : ‖y 0‖ ≤ |ρ| := (hy 0).trans (le_abs_self ρ)
      have h1 : ‖y 1‖ ≤ |ρ| := (hy 1).trans (le_abs_self ρ)
      nlinarith [norm_nonneg (y 0), norm_nonneg (y 1)]
  let g : EuclideanSpace ℝ (Fin 2) → Surface.plane.{w} false := ModelDisk.ofPlane
  have hg : {p : Surface.plane.{w} false | ∀ i, |ModelDisk.toPlane p i| ≤ ρ} =
      g '' {y : EuclideanSpace ℝ (Fin 2) | ∀ i, |y i| ≤ ρ} :=
    Set.ext fun p => ⟨fun h => ⟨_, h, ModelDisk.ofPlane_toPlane p⟩,
      fun ⟨y, hy, hyp⟩ => hyp ▸ fun i => hy i⟩
  rw [hg]
  exact hY.image ModelDisk.continuous_ofPlane.{w}

theorem range_shrinkHom_subset {r : ℝ} (hr : 0 < r) :
    range (Hom.toContinuousMap (c.shrinkHom hr)) ⊆ c.squares (r * (Real.pi / 2)) := by
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, p, rfl⟩ := c.exists_eq x
  rw [shrinkHom, c.isotopy_apply, c.mem_squares]
  intro i
  rw [toPlane_squareIsotopy_one, abs_mul, abs_of_pos hr]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  exact (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩)

theorem squares_subset_range_shrinkHom {r ρ : ℝ} (hr : 0 < r) (hρ : ρ < r * (Real.pi / 2)) :
    c.squares ρ ⊆ range (Hom.toContinuousMap (c.shrinkHom hr)) := by
  intro x hx
  obtain ⟨a, p, rfl⟩ := c.exists_eq x
  have hp := c.mem_squares.1 hx
  let q : Surface.plane.{w} false := ModelDisk.ofPlane
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm fun i => Real.tan (ModelDisk.toPlane p i / r))
  refine ⟨Hom.toContinuousMap (c.emb a) q, ?_⟩
  rw [shrinkHom, c.isotopy_apply]
  congr 1
  refine (ModelDisk.ofPlane_toPlane _).symm.trans ((congrArg _ (PiLp.ext fun i => ?_)).trans
    (ModelDisk.ofPlane_toPlane _))
  rw [toPlane_squareIsotopy_one]
  have h2 : |ModelDisk.toPlane p i / r| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr]
    linarith [hp i, mul_comm r (Real.pi / 2)]
  change r * Real.arctan (Real.tan (ModelDisk.toPlane p i / r)) = _
  rw [Real.arctan_tan (abs_lt.1 h2).1 (abs_lt.1 h2).2]
  field_simp

theorem exists_mem_squares (x : D) : ∃ n : ℕ, x ∈ c.squares n := by
  obtain ⟨a, p, rfl⟩ := c.exists_eq x
  obtain ⟨n, hn⟩ := exists_nat_ge (|ModelDisk.toPlane p 0| + |ModelDisk.toPlane p 1|)
  refine ⟨n, c.mem_squares.2 fun i => ?_⟩
  have h₀ := abs_nonneg (ModelDisk.toPlane p 0)
  have h₁ := abs_nonneg (ModelDisk.toPlane p 1)
  fin_cases i
  · change |ModelDisk.toPlane p 0| ≤ (n : ℝ)
    linarith
  · change |ModelDisk.toPlane p 1| ≤ (n : ℝ)
    linarith

theorem exists_subset_range_shrinkHom {L : Set D} (hL : IsCompact L) (r₀ : ℝ) :
    ∃ (r : ℝ) (hr : 0 < r), r₀ ≤ r ∧ L ⊆ range (Hom.toContinuousMap (c.shrinkHom hr)) := by
  let U : ℕ → Set D := fun n => range (Hom.toContinuousMap
    (c.shrinkHom (r := (n : ℝ) + 1 + |r₀|) (by positivity)))
  have hmono : ∀ {n m : ℕ}, n ≤ m → U n ⊆ U m := fun {n m} h => by
    rcases eq_or_lt_of_le h with rfl | h'
    · exact subset_rfl
    · refine (c.range_shrinkHom_subset _).trans (c.squares_subset_range_shrinkHom _ ?_)
      exact mul_lt_mul_of_pos_right (by simpa using h') Real.pi_div_two_pos
  have hcover : L ⊆ ⋃ n, U n := fun x _ => by
    obtain ⟨n, hn⟩ := c.exists_mem_squares x
    refine mem_iUnion.2 ⟨n, c.squares_subset_range_shrinkHom _ ?_ hn⟩
    have h1 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    nlinarith [abs_nonneg r₀, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨n, hn⟩ := hL.elim_directed_cover U (fun n => (Hom.isOpenEmbedding _).isOpen_range) hcover
    fun n m => ⟨max n m, hmono (le_max_left _ _), hmono (le_max_right _ _)⟩
  exact ⟨_, _, (le_abs_self r₀).trans (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]), hn⟩

theorem exists_squares_subset {ρ : ℝ} {U : Set D} (hU : IsOpen U) (h : c.squares ρ ⊆ U) :
    ∃ ρ', ρ < ρ' ∧ c.squares ρ' ⊆ U := by
  let S : ℕ → Set D := fun n => c.squares (ρ + 1 / ((n : ℝ) + 1)) \ U
  have hanti : ∀ {n m : ℕ}, n ≤ m → S m ⊆ S n := fun {n m} hnm =>
    sdiff_subset_sdiff_left (c.squares_mono (by
      have : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by simpa using hnm)
      linarith))
  by_contra hne
  push Not at hne
  have hS : ∀ n, (S n).Nonempty := fun n =>
    sdiff_nonempty.2 (hne _ (lt_add_of_pos_right ρ (by positivity)))
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun n m => ⟨max n m, hanti (le_max_left _ _), hanti (le_max_right _ _)⟩) hS
    (fun n => (c.isCompact_squares _).diff hU)
    (fun n => ((c.isCompact_squares _).diff hU).isClosed)
  obtain ⟨a, p, rfl⟩ := c.exists_eq x
  refine (mem_iInter.1 hx 0).2 (h (c.mem_squares.2 fun i => le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  linarith [c.mem_squares.1 (mem_iInter.1 hx n).1 i]

end DiskCover

/-- A map that sends the squares into an open set sends the shrunk union of planes there. -/
theorem DiskCover.range_shrinkHom_comp_subset {D M : Surface.{w} false} (c : DiskCover D) {r : ℝ}
    (hr : 0 < r) {e : D ⟶ M} {s : Set M}
    (he : MapsTo (Hom.toContinuousMap e) (c.squares (r * (Real.pi / 2))) s) :
    range (Hom.toContinuousMap (c.shrinkHom hr ≫ e)) ⊆ s := by
  rintro _ ⟨x, rfl⟩
  exact he (c.range_shrinkHom_subset hr ⟨x, rfl⟩)

variable (F : DiskFunctor.{v, u} (C := Surface.{w} false) (Surface.continuous_comp false)
  (Surface.IsDiskUnion false)) (M : Surface.{w} false)

/-- The shrink of a union of planes onto open squares. -/
def diskShrink (D : {D : Surface.{w} false // D.IsDiskUnion false}) (r : {r : ℝ // 0 < r}) :
    F.Shrink M D where
  src := D
  incl := (nonempty_diskCover D.2).some.shrinkHom r.2
  isEquivalence :=
    let γ : (⟨𝟙 D.1⟩ : FundamentalGroupoid (D.1 ⟶ D.1)) ⟶
        ⟨(nonempty_diskCover D.2).some.shrinkHom r.2⟩ :=
      Path.Homotopic.Quotient.mk ((nonempty_diskCover D.2).some.shrinkPath r.2)
    Functor.isEquivalence_of_iso ((F.mapId D).symm ≪≫ (F.map D D).mapIso (asIso γ))
  near W w :=
    ⟨{e | MapsTo (Hom.toContinuousMap e)
      ((nonempty_diskCover D.2).some.squares (r.1 * (Real.pi / 2)))
      (range (Hom.toContinuousMap w))},
      (ContinuousMap.isOpen_setOfPred_mapsTo ((nonempty_diskCover D.2).some.isCompact_squares _)
        (Hom.isOpenEmbedding w).isOpen_range).preimage continuous_subtype_val⟩
  lift W w :=
    { toFun := fun e => (Surface.exists_comp_eq_of_range_subset w _
        ((nonempty_diskCover D.2).some.range_shrinkHom_comp_subset r.2 e.2)).choose
      continuous_toFun := by
        refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
        refine (ContinuousMap.isInducing_postcomp (Hom.toContinuousMap w)
          (Hom.isOpenEmbedding w).isInducing).continuous_iff.2 ?_
        refine Continuous.congr (continuous_subtype_val.comp
          ((Surface.continuous_comp false D.1 D.1 M).comp
            ((continuous_const (y := (nonempty_diskCover D.2).some.shrinkHom r.2)).prodMk
              continuous_subtype_val))) fun e => ?_
        exact congrArg Subtype.val (Surface.exists_comp_eq_of_range_subset w _
          ((nonempty_diskCover D.2).some.range_shrinkHom_comp_subset r.2 e.2)).choose_spec.symm }
  lift_comp W w e := (Surface.exists_comp_eq_of_range_subset w _
    ((nonempty_diskCover D.2).some.range_shrinkHom_comp_subset r.2 e.2)).choose_spec
  mem_near {W w} a {e} h := by
    subst h
    intro x _
    exact ⟨_, rfl⟩
  directed {W W' w w' e} h h' := by
    let c := (nonempty_diskCover D.2).some
    obtain ⟨ρ, hρ, hsub⟩ := c.exists_squares_subset
      (U := Hom.toContinuousMap e ⁻¹'
        (range (Hom.toContinuousMap w) ∩ range (Hom.toContinuousMap w')))
      (((Hom.isOpenEmbedding w).isOpen_range.inter (Hom.isOpenEmbedding w').isOpen_range).preimage
        (Hom.toContinuousMap e).continuous) fun x hx => ⟨h hx, h' hx⟩
    have hπ := Real.pi_div_two_pos
    have hs : 0 < ρ / (Real.pi / 2) := div_pos ((mul_pos r.2 hπ).trans hρ) hπ
    have hrange : range (Hom.toContinuousMap (c.shrinkHom hs ≫ e)) ⊆
        range (Hom.toContinuousMap w) ∩ range (Hom.toContinuousMap w') := by
      rintro _ ⟨x, rfl⟩
      refine hsub ?_
      have := c.range_shrinkHom_subset hs ⟨x, rfl⟩
      rwa [div_mul_cancel₀ _ hπ.ne'] at this
    obtain ⟨a, ha⟩ := Surface.exists_comp_eq_of_range_subset w _ (hrange.trans inter_subset_left)
    obtain ⟨a', ha'⟩ :=
      Surface.exists_comp_eq_of_range_subset w' _ (hrange.trans inter_subset_right)
    refine ⟨D, c.shrinkHom hs ≫ e, a, a', ha, ha', fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := c.squares_subset_range_shrinkHom hs
      (by rw [div_mul_cancel₀ _ hπ.ne']; exact hρ) hx
    exact ⟨y, congrArg (Hom.toContinuousMap e) hy⟩

/-- The oriented surfaces with the disjoint unions of planes have enough shrinks over every
surface. -/
def diskShrinkSystem : F.ShrinkSystem M where
  mono W w := ⟨fun {Z} a b h => Subtype.ext (ContinuousMap.ext fun x =>
    Hom.injective w (congrArg (fun f => Hom.toContinuousMap f x) h))⟩
  Idx _ := {r : ℝ // 0 < r}
  shrink := diskShrink F M
  base _ := ⟨1, one_pos⟩
  exists_le {D₁ D} a i j := by
    let c := (nonempty_diskCover D.2).some
    let c₁ := (nonempty_diskCover D₁.2).some
    obtain ⟨r, hr, -, hsub⟩ := c.exists_subset_range_shrinkHom
      ((c.isCompact_squares (j.1 * (Real.pi / 2))).union
        ((c₁.isCompact_squares (i.1 * (Real.pi / 2))).image (Hom.toContinuousMap a).continuous)) 0
    have h₁ : range (Hom.toContinuousMap (c.shrinkHom j.2)) ⊆
        range (Hom.toContinuousMap (c.shrinkHom hr)) :=
      (c.range_shrinkHom_subset j.2).trans (subset_union_left.trans hsub)
    have h₂ : range (Hom.toContinuousMap (c₁.shrinkHom i.2 ≫ a)) ⊆
        range (Hom.toContinuousMap (c.shrinkHom hr)) := by
      rintro _ ⟨x, rfl⟩
      exact hsub (Or.inr ⟨_, c₁.range_shrinkHom_subset i.2 ⟨x, rfl⟩, rfl⟩)
    obtain ⟨f, hf⟩ := Surface.exists_comp_eq_of_range_subset _ _ h₁
    obtain ⟨g, hg⟩ := Surface.exists_comp_eq_of_range_subset _ _ h₂
    exact ⟨⟨r, hr⟩, f, g, hf, hg⟩

end FactorizationHomology.Bridge

end
