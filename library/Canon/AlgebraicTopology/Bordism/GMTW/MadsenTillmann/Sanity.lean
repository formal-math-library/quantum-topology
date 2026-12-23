import Canon.AlgebraicTopology.Bordism.GMTW.MadsenTillmann
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Tests of the Madsen–Tillmann spectrum and its delooped infinite loop space

The fibres are orthogonal to the planes, only the sphere bundle is collapsed, the spaces below the
dimension are points, the structure maps add the new coordinate `2 s - 1`, and the stages inject
into the colimit.
-/

noncomputable section

namespace GMTW.MadsenTillmannSanity

open CategoryTheory Limits Matrix Topology
open scoped Topology.Homotopy unitInterval

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The class of a vector of the disc bundle. -/
def mk {n : ℕ} (q : ThomSpace.disc (complement θ n)) : thomLevel θ n := Quot.mk _ (.inl q)

/-- The point over which a class lies and its vector, unless it is the point at infinity. -/
def interior {n : ℕ} : thomLevel θ n → Option (Over θ n × (Fin n → ℝ)) :=
  Quot.lift (Sum.elim (fun q => if ‖q.1.2‖ = 1 then none else some q.1) fun _ => none) (by
    rintro _ _ ⟨q, rfl, rfl, hq⟩
    exact if_pos hq)

theorem interior_mk {n : ℕ} (q : ThomSpace.disc (complement θ n)) :
    interior θ (mk θ q) = if ‖q.1.2‖ = 1 then none else some q.1 :=
  rfl

theorem interior_infinity {n : ℕ} : interior θ (infinity θ n) = none := rfl

/-- Exactly the sphere bundle is collapsed to infinity. -/
theorem mk_eq_infinity_iff {n : ℕ} (q : ThomSpace.disc (complement θ n)) :
    mk θ q = infinity θ n ↔ ‖q.1.2‖ = 1 := by
  refine ⟨fun h => by_contra fun hq => ?_, fun h => Quot.sound ⟨q, rfl, rfl, h⟩⟩
  have h' := congrArg (interior θ) h
  simp [interior, mk, infinity, hq] at h'

/-- Off the sphere bundle nothing is identified. -/
theorem interior_injective {n : ℕ} : Function.Injective (interior θ (n := n)) := by
  intro a b h
  induction a using Quot.ind with | mk a => ?_
  induction b using Quot.ind with | mk b => ?_
  have hinf : ∀ q : ThomSpace.disc (complement θ n), ‖q.1.2‖ = 1 → mk θ q = infinity θ n :=
    fun q => (mk_eq_infinity_iff θ q).2
  rcases a with q | _ <;> rcases b with q' | _ <;> simp only [interior, Sum.elim_inl, Sum.elim_inr] at h
  · split_ifs at h with h1 h2
    · exact (hinf q h1).trans (hinf q' h2).symm
    · exact congrArg (mk θ) (Subtype.ext (Option.some.inj h))
  · split_ifs at h with h1
    exact hinf q h1
  · split_ifs at h with h1
    exact (hinf q' h1).symm
  · rfl

/-- A vector of the plane lies in the fibre only when it is zero. -/
theorem eq_zero_of_mem_plane {n : ℕ} (x : Over θ n) (v : EuclideanSpace ℝ (Fin n))
    (hv : TopCat.finiteCoordinates n v ∈ (θ x.1).1) (h : complement θ n x *ᵥ v.ofLp = v.ofLp) :
    v = 0 :=
  inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1
    ((complement_mulVec_eq_iff θ x v.ofLp).1 h) v hv)

/-- A level without planes is the point at infinity. -/
theorem eq_infinity_of_isEmpty {n : ℕ} [IsEmpty (Over θ n)] (t : thomLevel θ n) :
    t = infinity θ n := by
  induction t using Quot.ind with
  | mk a =>
    rcases a with q | _
    · exact isEmptyElim q.1.1
    · rfl

/-- The structure map adds the coordinate `2 s - 1`. -/
theorem structureMap_mk {n : ℕ} (q : ThomSpace.disc (complement θ n)) (s : I) :
    structureMap θ n (mk θ q, s) = mk θ ⟨((⟨q.1.1.1, q.1.1.2.trans le_range_succ⟩ : Over θ (n + 1)),
      Fin.snoc (α := fun _ => ℝ) q.1.2 (2 * (s : ℝ) - 1)), snoc_mem_disc θ q s⟩ :=
  rfl

/-- The zero vector over a point. -/
def zeroVector {n : ℕ} (x : Over θ n) : ThomSpace.disc (complement θ n) :=
  ⟨(x, 0), by simp [ThomSpace.disc]⟩

/-- Two heights of the suspension over the zero section go to two points. -/
theorem structureMap_ne {n : ℕ} (x : Over θ n) {s t : I} (hs : 0 < (s : ℝ) ∧ (s : ℝ) < 1)
    (h : s ≠ t) :
    structureMap θ n (mk θ (zeroVector θ x), s) ≠ structureMap θ n (mk θ (zeroVector θ x), t) := by
  intro he
  have hlt : ‖Fin.snoc (α := fun _ => ℝ) (0 : Fin n → ℝ) (2 * (s : ℝ) - 1)‖ < 1 := by
    refine (pi_norm_lt_iff one_pos).2 fun k => ?_
    induction k using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, Real.norm_eq_abs]
      exact abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    | cast i => simp
  have h' := congrArg (interior θ) he
  rw [structureMap_mk, structureMap_mk, interior_mk, interior_mk] at h'
  replace h' := (if_neg hlt.ne).symm.trans h'
  by_cases ht : ‖Fin.snoc (α := fun _ => ℝ) (0 : Fin n → ℝ) (2 * (t : ℝ) - 1)‖ = 1
  · exact Option.some_ne_none _ (h'.trans (if_pos ht))
  have hv := congrFun (congrArg Prod.snd (Option.some.inj (h'.trans (if_neg ht)))) (Fin.last n)
  simp only [Fin.snoc_last] at hv
  exact h (Subtype.ext (by linarith))

/-- The middle height. -/
def half : I := ⟨1 / 2, by norm_num⟩

theorem snoc_half {n : ℕ} (v : Fin n → ℝ) :
    Fin.snoc (α := fun _ => ℝ) v (2 * (half : ℝ) - 1) = Fin.snoc (α := fun _ => ℝ) v 0 ∧
      ‖Fin.snoc (α := fun _ => ℝ) v 0‖ = ‖v‖ := by
  refine ⟨by simp [half], le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)⟩
  · induction k using Fin.lastCases with
    | last => simp
    | cast i => simpa using norm_le_pi_norm v i
  · simpa using norm_le_pi_norm (Fin.snoc (α := fun _ => ℝ) v 0) i.castSucc

/-- At the middle height the structure map puts `0` in the new coordinate. -/
theorem interior_structureMap_half {n : ℕ} (t : thomLevel θ n) :
    interior θ (structureMap θ n (t, half)) = (interior θ t).map fun p =>
      ((⟨p.1.1, p.1.2.trans le_range_succ⟩ : Over θ (n + 1)), Fin.snoc (α := fun _ => ℝ) p.2 0) := by
  induction t using Quot.ind with | mk a => ?_
  rcases a with q | _
  · change interior θ (structureMap θ n (mk θ q, half)) = (interior θ (mk θ q)).map _
    rw [structureMap_mk, interior_mk, interior_mk]
    have hn : ‖Fin.snoc (α := fun _ => ℝ) q.1.2 (2 * (half : ℝ) - 1)‖ = ‖q.1.2‖ := by
      rw [(snoc_half q.1.2).1, (snoc_half q.1.2).2]
    dsimp only
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hn.symm.trans h1) h2
    · exact absurd (hn.trans h2) h1
    · exact congrArg some (Prod.ext rfl (snoc_half q.1.2).1)
  · rfl

/-- At the middle height the structure map is injective. -/
theorem injective_structureMap_half (n : ℕ) :
    Function.Injective fun t => structureMap θ n (t, half) := by
  intro a b h
  have h' := congrArg (interior θ) h
  simp only [interior_structureMap_half] at h'
  refine interior_injective θ (Option.map_injective (fun p p' e => ?_) h')
  obtain ⟨hx, hv⟩ := Prod.ext_iff.1 e
  exact Prod.ext (Subtype.ext (congrArg Subtype.val hx :))
    (funext fun i => by simpa using congrFun hv i.castSucc)

/-- `f ↦ ((p, s) ↦ σ (f p, s))`. -/
theorem loopsSucc_apply {n : ℕ} (f : loops θ n) (p : Fin (n + 1) → I) :
    (loopsSucc θ n f).1 p = structureMap θ (n + 1) (f.1 (Fin.init p), p (Fin.last n)) :=
  rfl

theorem injective_loopsSucc (n : ℕ) : Function.Injective (loopsSucc θ n) := fun f g h =>
  GenLoop.ext _ _ fun p => injective_structureMap_half θ (n + 1) (by
    have h' := DFunLike.congr_fun (congrArg Subtype.val h) (Fin.snoc (α := fun _ => I) p half)
    rw [loopsSucc_apply, loopsSucc_apply, Fin.init_snoc, Fin.snoc_last] at h'
    exact h')

/-- The sequence of loop spaces. -/
abbrev stages : ℕ ⥤ TopCat.{0} :=
  Functor.ofSequence (X := fun n => TopCat.of (loops θ n)) fun n => TopCat.ofHom (loopsSucc θ n)

/-- The map from a stage to the infinite loop space. -/
def stage (n : ℕ) (f : loops θ n) : infiniteLoop θ := colimit.ι (stages θ) n f

/-- A loop and its suspension are one point of the colimit. -/
theorem stage_loopsSucc (n : ℕ) (f : loops θ n) :
    stage θ (n + 1) (loopsSucc θ n f) = stage θ n f := by
  have h := ConcreteCategory.congr_hom (colimit.w (stages θ) (homOfLE (Nat.le_succ n))) f
  rw [Functor.ofSequence_map_homOfLE_succ] at h
  exact h

theorem injective_stages_map {i : ℕ} : ∀ {k : ℕ} (φ : i ⟶ k),
    Function.Injective ((stages θ).map φ) := by
  intro k φ
  induction k with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.1 (leOfHom φ)
    intro a b h
    simpa [Subsingleton.elim φ (𝟙 0)] using h
  | succ k ih =>
    rcases (leOfHom φ).eq_or_lt with rfl | hlt
    · intro a b h
      simpa [Subsingleton.elim φ (𝟙 (k + 1))] using h
    · have hik : i ≤ k := Nat.lt_succ_iff.1 hlt
      rw [Subsingleton.elim φ (homOfLE hik ≫ homOfLE (Nat.le_succ k)), Functor.map_comp,
        Functor.ofSequence_map_homOfLE_succ]
      exact (injective_loopsSucc θ k).comp (ih (homOfLE hik))

/-- Every stage injects into the infinite loop space. -/
theorem injective_stage (n : ℕ) : Function.Injective (stage θ n) := by
  intro f g h
  have hc := isColimitOfPreserves (forget TopCat.{0}) (colimit.isColimit (stages θ))
  obtain ⟨k, φ, ψ, e⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc).1 h
  rw [Subsingleton.elim ψ φ] at e
  exact injective_stages_map θ φ e

/-- The stages inject compatibly into the infinite loop space. -/
theorem exists_stages : ∃ ι : ∀ n, loops θ n → infiniteLoop θ,
    (∀ n, Function.Injective (ι n)) ∧ ∀ n f, ι (n + 1) (loopsSucc θ n f) = ι n f :=
  ⟨stage θ, injective_stage θ, stage_loopsSucc θ⟩

/-! ### Lines -/

/-- The time line and a spatial line of `ℝ^∞`. -/
def axis (i : ℕ) : C(Unit, TopCat.infiniteGrassmannian 1) :=
  ContinuousMap.const Unit ⟨Submodule.span ℝ {Finsupp.single i 1}, by
    rw [← Module.finrank_eq_rank, finrank_span_singleton (by simp)]⟩

theorem mem_plane_axis {i : ℕ} {p : ℕ →₀ ℝ} :
    p ∈ ((axis i) ()).1 ↔ ∃ c : ℝ, c • Finsupp.single i 1 = p :=
  Submodule.mem_span_singleton

/-- No line lies in `ℝ⁰`. -/
instance : IsEmpty (Over (axis 0) 0) := ⟨fun x => by
  obtain ⟨w, hw⟩ := x.2 (mem_plane_axis.2 ⟨1, one_smul _ _⟩)
  simpa [TopCat.finiteCoordinates_apply] using DFunLike.congr_fun hw 0⟩

theorem exists_over (n : ℕ) (h : 0 < n) : ∃ x : Over (axis 0) n, x.1 = () := by
  refine ⟨⟨(), fun p hp => ?_⟩, rfl⟩
  obtain ⟨c, rfl⟩ := mem_plane_axis.1 hp
  refine ⟨WithLp.toLp 2 (Pi.single ⟨0, h⟩ c), Finsupp.ext fun k => ?_⟩
  rw [TopCat.finiteCoordinates_apply]
  rcases k with _ | k
  · simp [h]
  · split_ifs <;> simp [Fin.ext_iff]

/-- In `ℝ²` the fibre over the first axis is the second one. -/
theorem complement_axis (x : Over (axis 0) 2) :
    complement (axis 0) 2 x *ᵥ ![0, 1] = ![0, 1] ∧
      complement (axis 0) 2 x *ᵥ ![1, 0] ≠ ![1, 0] := by
  rw [ne_eq, complement_mulVec_eq_iff, complement_mulVec_eq_iff, Submodule.mem_orthogonal,
    Submodule.mem_orthogonal]
  refine ⟨fun u hu => ?_, fun h => ?_⟩
  · obtain ⟨c, hc⟩ := mem_plane_axis.1 (show TopCat.finiteCoordinates 2 u ∈ ((axis 0) ()).1 from hu)
    have h1 := DFunLike.congr_fun hc 1
    simp [TopCat.finiteCoordinates_apply] at h1
    simp [PiLp.inner_apply, Fin.sum_univ_two, ← h1]
  · have := h (WithLp.toLp 2 ![1, 0]) (show TopCat.finiteCoordinates 2 _ ∈ ((axis 0) x.1).1 from
      mem_plane_axis.2 ⟨1, Finsupp.ext fun k => by
        rw [TopCat.finiteCoordinates_apply]
        rcases k with _ | _ | k <;> simp⟩)
    simp at this

/-- The infinite loop space of a line is no point. -/
theorem nontrivial_infiniteLoop : Nontrivial (infiniteLoop (axis 0)) := by
  obtain ⟨x, -⟩ := exists_over 1 one_pos
  refine ⟨⟨stage (axis 0) 0 ⟨ContinuousMap.const _ (mk (axis 0) (zeroVector (axis 0) x)),
      fun _ ⟨i, _⟩ => i.elim0⟩, stage (axis 0) 0 GenLoop.const, fun h => ?_⟩⟩
  have h' := DFunLike.congr_fun (congrArg Subtype.val (injective_stage (axis 0) 0 h)) Fin.elim0
  have := (mk_eq_infinity_iff (axis 0) _).1 h'
  simp [zeroVector] at this

end GMTW.MadsenTillmannSanity

end
