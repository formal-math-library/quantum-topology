/-
Embeddings of the plane in a surface diffeomorphic to the plane have inverses up to isotopy.
-/
import Canon.Lemmas.FactorizationHomology.PlaneShrink
import Canon.Lemmas.FactorizationHomology.SurfaceFactor
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IsotopyEquivalence

/-!
# Embeddings of the plane up to isotopy

The identity of the plane is joined by a path of framed, or oriented, embeddings to embeddings
with arbitrarily small image.  So every embedding `g : ℝ² ⟶ U`, where `U` is the image of some
embedding of the plane, has an inverse up to isotopy.

* `FactorizationHomology.Surface.joined_planeProdHom a b`: `(x, y) ↦ (a x, b y)` is isotopic to
  the identity.
* `FactorizationHomology.Surface.exists_joined_id_range_subset`: the identity of the plane is
  isotopic to an embedding with image in a given non-empty open subset.
* `FactorizationHomology.Surface.isIsotopyEquivalence_of_surjective`: the inverse up to isotopy.
-/

universe u

open scoped Topology
open CategoryTheory InfinityCat

noncomputable section

namespace FactorizationHomology

namespace Surface

variable {s : Bool}

/-- Composition with fixed embeddings on both sides preserves isotopies. -/
theorem joined_comp {L M N P : Surface.{u} s} (a : L ⟶ M) {f g : M ⟶ N} (b : N ⟶ P)
    (h : Joined f g) : Joined (a ≫ f ≫ b) (a ≫ g ≫ b) :=
  h.map ((Surface.continuous_comp s L M P).comp (continuous_const.prodMk
    ((Surface.continuous_comp s M N P).comp (continuous_id.prodMk continuous_const))))

/-- Composition with a fixed embedding on the right preserves isotopies. -/
theorem joined_comp_right {M N P : Surface.{u} s} {f g : M ⟶ N} (b : N ⟶ P) (h : Joined f g) :
    Joined (f ≫ b) (g ≫ b) := by
  simpa using joined_comp (𝟙 M) b h

/-- Composition with a fixed embedding on the left preserves isotopies. -/
theorem joined_comp_left {L M N : Surface.{u} s} (a : L ⟶ M) {f g : M ⟶ N} (h : Joined f g) :
    Joined (a ≫ f) (a ≫ g) := by
  simpa using joined_comp a (𝟙 N) h

/-- An embedding whose image contains the image of an embedding isotopic to the identity of
the target has a left inverse up to isotopy. -/
theorem exists_joined_comp_id {M N : Surface.{u} s} (g : M ⟶ N) {h : N ⟶ N}
    (hh : Joined (𝟙 N) h)
    (hr : Set.range (Hom.toContinuousMap h) ⊆ Set.range (Hom.toContinuousMap g)) :
    ∃ l : N ⟶ M, Joined (l ≫ g) (𝟙 N) := by
  obtain ⟨l, rfl⟩ := exists_comp_eq_of_range_subset g h hr
  exact ⟨l, hh.symm⟩

/-- If `l` is a left inverse of `g` up to isotopy and has a left inverse up to isotopy itself,
then `g` has an inverse up to isotopy. -/
theorem isIsotopyEquivalence_of_joined {M N : Surface.{u} s} {g : M ⟶ N} {l : N ⟶ M}
    {m : M ⟶ N} (h1 : Joined (l ≫ g) (𝟙 N)) (h2 : Joined (m ≫ l) (𝟙 M)) :
    IsIsotopyEquivalence g := by
  refine ⟨l, ?_, h1⟩
  have hgm : Joined g m := by
    have a := joined_comp_right g h2.symm
    have b := joined_comp_left m h1
    rw [Category.id_comp] at a
    rw [Category.comp_id] at b
    rw [Category.assoc] at a
    exact a.trans b
  exact (joined_comp_right l hgm).trans h2

/-- The framed embeddings given by products of increasing maps are continuous in parameters on
which the maps and their derivatives depend continuously. -/
theorem continuous_framedPlaneProd {T : Type*} [TopologicalSpace T] (a b : T → IncreasingMap)
    (ha : Continuous fun q : T × ℝ => a q.1 q.2) (hb : Continuous fun q : T × ℝ => b q.1 q.2)
    (ha' : Continuous fun q : T × ℝ => deriv (a q.1) q.2)
    (hb' : Continuous fun q : T × ℝ => deriv (b q.1) q.2) :
    Continuous fun t => framedPlaneProd.{u} (a t) (b t) := by
  have hcoord : ∀ {Q : Type u} [TopologicalSpace Q] (i : Fin 2)
      (g : C(Q, Surface.plane.{u} true)), Continuous fun q => ModelDisk.toPlane (g q) i :=
    fun i g => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      (ModelDisk.continuous_toPlane.comp g.continuous)
  have hx : ∀ i : Fin 2, Continuous fun p : Surface.plane.{u} true => ModelDisk.toPlane p i :=
    fun i => hcoord i (ContinuousMap.id _)
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun q : T × Surface.plane.{u} true =>
      ModelDisk.ofPlane.{u} (PlaneMap.prod (a q.1) (b q.1) (ModelDisk.toPlane q.2))
    refine ModelDisk.continuous_ofPlane.comp ?_
    unfold PlaneMap.prod
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact ha.comp (continuous_fst.prodMk ((hx 0).comp continuous_snd))
    · exact hb.comp (continuous_fst.prodMk ((hx 1).comp continuous_snd))
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine continuous_diagUnit (T := T × Surface.plane.{u} true × unitInterval)
      (d := fun q => prodEntry (a q.1) (b q.1) q.2)
      (fun q => prodEntry_ne_zero (a q.1) (b q.1) q.2) fun i => ?_
    have ht : Continuous fun q : T × Surface.plane.{u} true × unitInterval => (q.2.2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    unfold prodEntry
    fin_cases i
    · exact ((continuous_const.sub ht).mul (ha'.comp (continuous_fst.prodMk
        ((hx 0).comp (continuous_fst.comp continuous_snd))))).add ht
    · exact ((continuous_const.sub ht).mul (hb'.comp (continuous_fst.prodMk
        ((hx 1).comp (continuous_fst.comp continuous_snd))))).add ht

/-- The product of the identities of the line is the identity of the plane, framed or
oriented. -/
theorem planeProdHom_id :
    planeProdHom.{u} s IncreasingMap.id IncreasingMap.id = 𝟙 (Surface.plane s) := by
  cases s with
  | false => exact planeProd_id
  | true =>
    have h1 : PlaneMap.prod IncreasingMap.id IncreasingMap.id = id := PlaneMap.prod_id
    refine FramedEmbedding.ext (ContinuousMap.ext fun x => ?_) (ContinuousMap.ext fun q =>
      Units.ext ?_)
    · change ModelDisk.planeMap.{u} (PlaneMap.prod IncreasingMap.id IncreasingMap.id) x = x
      rw [h1]
      rfl
    · change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (Matrix.diagonal (prodEntry IncreasingMap.id IncreasingMap.id q)) = 1
      have h2 : prodEntry IncreasingMap.id IncreasingMap.id q = fun _ => (1 : ℝ) := by
        funext i
        have hd : ∀ x : ℝ, deriv (IncreasingMap.id : ℝ → ℝ) x = 1 := fun x => deriv_id x
        fin_cases i <;> simp [prodEntry, hd]
      rw [h2, Matrix.diagonal_one, map_one]

/-- The straight paths from the identity of the line to two increasing maps give a continuous
family of framed, or oriented, embeddings of the plane. -/
theorem continuous_planeProdHom_mix (a b : IncreasingMap) :
    Continuous fun t : unitInterval => planeProdHom.{u} s (IncreasingMap.mix t IncreasingMap.id a)
      (IncreasingMap.mix t IncreasingMap.id b) := by
  have hd : ∀ c : IncreasingMap, Continuous fun q : unitInterval × ℝ =>
      deriv (IncreasingMap.mix q.1 IncreasingMap.id c) q.2 := fun c => by
    have hc : Continuous (deriv c) := c.contDiff.continuous_deriv (by simp)
    have he : (fun q : unitInterval × ℝ => deriv (IncreasingMap.mix q.1 IncreasingMap.id c) q.2) =
        fun q => (1 - (q.1 : ℝ)) * 1 + (q.1 : ℝ) * deriv c q.2 := funext fun q =>
      (((hasDerivAt_id q.2).const_mul (1 - (q.1 : ℝ))).add
        ((c.hasDerivAt q.2).const_mul (q.1 : ℝ))).deriv
    rw [he]
    fun_prop
  cases s with
  | false =>
    exact continuous_planeProd _ _ (IncreasingMap.continuous_mix _ a)
      (IncreasingMap.continuous_mix _ b)
  | true =>
    exact continuous_framedPlaneProd _ _ (IncreasingMap.continuous_mix _ a)
      (IncreasingMap.continuous_mix _ b) (hd a) (hd b)

/-- The embedding `(x, y) ↦ (a x, b y)` of the plane is isotopic to the identity, as a framed
and as an oriented embedding: by the straight paths from the identity of the line. -/
theorem joined_planeProdHom (a b : IncreasingMap) :
    Joined (𝟙 (Surface.plane.{u} s)) (planeProdHom s a b) := by
  refine ⟨⟨⟨_, continuous_planeProdHom_mix a b⟩, ?_, ?_⟩⟩
  · simp only [IncreasingMap.mix_zero, planeProdHom_id]
  · simp only [IncreasingMap.mix_one]

/-- The identity of the plane is isotopic to an embedding with image in a given non-empty open
subset. -/
theorem exists_joined_id_range_subset {O : Set (Surface.plane.{u} s)} (hO : IsOpen O)
    (hne : O.Nonempty) :
    ∃ j : Surface.plane.{u} s ⟶ Surface.plane.{u} s,
      Joined (𝟙 _) j ∧ Set.range (Hom.toContinuousMap j) ⊆ O := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hO.preimage ModelDisk.continuous_ofPlane.{u})
    (ModelDisk.toPlane x) hx
  have hr : 0 < ε / 4 := by positivity
  refine ⟨_, joined_planeProdHom (IncreasingMap.arctanBox (ModelDisk.toPlane x 0) hr)
    (IncreasingMap.arctanBox (ModelDisk.toPlane x 1) hr), ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [toContinuousMap_planeProdHom]
  refine hball ?_
  have h : ∀ i, |IncreasingMap.arctanBox (ModelDisk.toPlane x i) hr (ModelDisk.toPlane y i) -
      ModelDisk.toPlane x i| < ε / 2 := fun i =>
    (IncreasingMap.abs_arctanBox_sub_lt _ hr _).trans_le (by linarith)
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    Real.sqrt_lt' hε]
  calc _ ≤ (ε / 2) ^ 2 + (ε / 2) ^ 2 := add_le_add
        (pow_le_pow_left₀ (abs_nonneg _) (h 0).le 2) (pow_le_pow_left₀ (abs_nonneg _) (h 1).le 2)
    _ < ε ^ 2 := by nlinarith

/-- An embedding of the plane in a surface `U` that is the image of an embedding of the plane
has an inverse up to isotopy. -/
theorem isIsotopyEquivalence_of_surjective {U : Surface.{u} s}
    (φ : Surface.plane.{u} s ⟶ U) (hφ : Function.Surjective (Hom.toContinuousMap φ))
    (g : Surface.plane.{u} s ⟶ U) : IsIsotopyEquivalence g := by
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_range_subset φ (𝟙 U) fun y _ => hφ y
  have hleft : ∀ k : Surface.plane.{u} s ⟶ U, ∃ l : U ⟶ Surface.plane.{u} s,
      Joined (l ≫ k) (𝟙 U) := fun k => by
    obtain ⟨j, hj, hjr⟩ := exists_joined_id_range_subset
      ((Hom.isOpenEmbedding k).isOpen_range.preimage (Hom.toContinuousMap φ).continuous)
      ((hφ (Hom.toContinuousMap k (ModelDisk.ofPlane 0))).imp fun x hx => ⟨_, hx.symm⟩)
    refine exists_joined_comp_id k (h := ψ ≫ j ≫ φ) ?_ ?_
    · have h := joined_comp ψ φ hj
      rwa [Category.id_comp, hψ] at h
    · rintro _ ⟨y, rfl⟩
      rw [Hom.toContinuousMap_comp, Hom.toContinuousMap_comp]
      exact hjr ⟨_, rfl⟩
  obtain ⟨l, hl⟩ := hleft g
  obtain ⟨j, hj, hjr⟩ := exists_joined_id_range_subset
    (Hom.isOpenEmbedding (φ ≫ l)).isOpen_range ⟨_, ModelDisk.ofPlane 0, rfl⟩
  obtain ⟨k, hk⟩ := exists_joined_comp_id (φ ≫ l) hj hjr
  rw [← Category.assoc] at hk
  exact isIsotopyEquivalence_of_joined hl hk

end Surface

end FactorizationHomology
