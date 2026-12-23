/-
Tests for the operations on stratifications.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Operations
import Canon.Geometry.Manifold.Stratified.Oriented.DisjointUnion
import Canon.Lemmas.OrientedStratified.Interior
import Canon.Lemmas.OrientedStratified.OpenProduct
import Canon.Geometry.Manifold.Stratified.Oriented.Collared.Sanity
import Canon.Geometry.Manifold.Stratified.Oriented.Sanity

/-!
# Operations on stratifications

Gluing keeps each piece and is determined by them; reversal flips every sign and undoes itself;
a product with the half line raises strata by one dimension, has the product charts with the same
signs and the end as boundary, and its interior is the product with the open line.
-/

noncomputable section

namespace OrientedStratified.OperationsSanity

open Set Filter Topology TopologicalSpace SignedModel

universe u

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y]

theorem glue_keeps_pieces [T2Space X] [SecondCountableTopology X]
    (hC : C = fullSpace ∨ C = halfSpace) {ι : Type} {W : ι → Type u} [∀ i, TopologicalSpace (W i)]
    (T : ∀ i, Stratification C n (W i)) (f : ∀ i, W i → X) (hf : ∀ i, IsOpenEmbedding (f i))
    (hcover : ∀ x, ∃ i, x ∈ range (f i))
    (hcompat : ∀ i k y, f i y ∈ range (f k) →
      ∃ φ, (T i).IsOrientedIsoAt (T k) φ y ∧ f k ∘ φ =ᶠ[𝓝 y] f i) (i : ι) (j : ℕ) (y : W i) :
    (T i).IsOrientedIsoAt (Stratification.glue T f hf hcover hcompat hC) (f i) y ∧
      (f i y ∈ (Stratification.glue T f hf hcover hcompat hC).stratum j ↔ y ∈ (T i).stratum j) :=
  ⟨Stratification.isOrientedIsoAt_glue T f hf hcover hcompat hC i y,
    Stratification.glue_stratum_iff T f hf hcompat i j y⟩

theorem glue_orientation_unique [T2Space X] [SecondCountableTopology X]
    (hC : C = fullSpace ∨ C = halfSpace) {ι : Type} {W : ι → Type u} [∀ i, TopologicalSpace (W i)]
    (T : ∀ i, Stratification C n (W i)) (f : ∀ i, W i → X) (hf : ∀ i, IsOpenEmbedding (f i))
    (hcover : ∀ x, ∃ i, x ∈ range (f i))
    (hcompat : ∀ i k y, f i y ∈ range (f k) →
      ∃ φ, (T i).IsOrientedIsoAt (T k) φ y ∧ f k ∘ φ =ᶠ[𝓝 y] f i)
    (S : Stratification C n X) (h : ∀ i y, (T i).IsOrientedIsoAt S (f i) y) :
    (Stratification.glue T f hf hcover hcompat hC).orientation = S.orientation := by
  refine MaximalAtlas.ext_of_isIsoAt fun x => ?_
  obtain ⟨i, y, rfl⟩ := hcover x
  exact ((Stratification.isOrientedIsoAt_glue T f hf hcover hcompat hC i y).of_comp_right (h i y)).1

theorem rev_keeps_strata (S : Stratification C n X) (j : ℕ) : S.rev.stratum j = S.stratum j := rfl

theorem rev_charts (S : Stratification C n X)
    (e : OpenPartialHomeomorph X (SignedModel (C n))) (he : e ∈ S.orientation.charts) :
    ∃ e' ∈ S.rev.orientation.charts, e'.source = e.source ∧
      ∀ x ∈ e.source, (e' x).1 = -(e x).1 ∧ (e' x).2 = (e x).2 := by
  refine ⟨e.trans (mulSign (-1)).toOpenPartialHomeomorph,
    MaximalAtlas.trans_mem_push _ _ rfl Stratification.rev_mem_degreeGroupoid he, by simp,
    fun x _ => ⟨?_, rfl⟩⟩
  show (-1 : ℤˣ) * (e x).1 = -(e x).1
  rw [neg_mul, one_mul]

theorem rev_strata_charts (S : Stratification C n X) (j : ℕ)
    (e : OpenPartialHomeomorph (S.stratum j) (SignedModel (C j)))
    (he : e ∈ (S.strataAtlas j).charts) :
    ∃ e' ∈ (S.rev.strataAtlas j).charts, ∀ x ∈ e.source,
      x ∈ e'.source ∧ (e' x).1 = -(e x).1 ∧ (e' x).2 = (e x).2 := by
  refine ⟨e.trans (mulSign (-1)).toOpenPartialHomeomorph,
    MaximalAtlas.trans_mem_push _ _ rfl Stratification.rev_mem_smoothGroupoid he,
    fun x hx => ⟨⟨hx, trivial⟩, ?_, rfl⟩⟩
  show (-1 : ℤˣ) * (e x).1 = -(e x).1
  rw [neg_mul, one_mul]

theorem rev_rev_orientation (S : Stratification C n X) :
    S.rev.rev.orientation = S.orientation := by
  refine MaximalAtlas.ext_of_isIsoAt fun x => ?_
  obtain ⟨e, he, hx⟩ := S.orientation.exists_mem_source x
  have h1 := MaximalAtlas.trans_mem_push S.orientation (mulSign (-1)).toOpenPartialHomeomorph rfl
    Stratification.rev_mem_degreeGroupoid he
  have h2 := MaximalAtlas.trans_mem_push S.rev.orientation
    (mulSign (-1)).toOpenPartialHomeomorph rfl Stratification.rev_mem_degreeGroupoid h1
  refine ⟨_, h2, e, he, ⟨⟨hx, trivial⟩, trivial⟩, fun y hy => hy.1.1, fun y _ => ?_⟩
  refine Prod.ext ?_ rfl
  show (e y).1 = (-1 : ℤˣ) * ((-1 : ℤˣ) * (e y).1)
  rw [← mul_assoc, Int.units_mul_self, one_mul]

theorem prodHalf_strata (S : Stratification fullSpace n X) (j : ℕ) (p : X × (Ici 0 : Set ℝ)) :
    (p ∈ S.prodHalf.stratum (j + 1) ↔ p.1 ∈ S.stratum j) ∧ p ∉ S.prodHalf.stratum 0 ∧
      (p ∈ S.prodHalf.interior ↔ 0 < (p.2 : ℝ)) :=
  ⟨Stratification.mem_stratumOf_prodSkeleton, fun h => h.1,
    Stratification.mem_interior_prodHalf_iff S p⟩

theorem prodHalf_charts (S : Stratification fullSpace n X)
    (e : OpenPartialHomeomorph X (SignedModel (fullSpace n))) (he : e ∈ S.orientation.charts) :
    ∃ E ∈ S.prodHalf.orientation.charts, ∀ p : X × (Ici 0 : Set ℝ), p.1 ∈ e.source →
      p ∈ E.source ∧ (E p).1 = (e p.1).1 ∧
        ((E p).2 : Fin (n + 1) → ℝ) (Fin.last n) = p.2 ∧
          Fin.init ((E p).2 : Fin (n + 1) → ℝ) = (e p.1).2 := by
  refine ⟨MaximalAtlas.prodChart (Ici 0) e, MaximalAtlas.prodChart_mem_prod
    (G' := degreeGroupoid (lastIn n (Ici 0))) S.orientation
    (fun _ => liftPartial_mem_degreeGroupoid (Ici 0)) he,
    fun p hp => ⟨⟨⟨hp, trivial⟩, trivial⟩, rfl,
      Fin.snoc_last (α := fun _ : Fin (n + 1) => ℝ) _ _,
      Fin.init_snoc (α := fun _ : Fin (n + 1) => ℝ) _ _⟩⟩

theorem prodHalf_strata_charts (S : Stratification fullSpace n X) (j : ℕ)
    (e : OpenPartialHomeomorph (S.stratum j) (SignedModel (fullSpace j)))
    (he : e ∈ (S.strataAtlas j).charts) :
    ∃ E ∈ (S.prodHalf.strataAtlas (j + 1)).charts,
      ∀ (x : S.stratum j) (q : S.prodHalf.stratum (j + 1)), (q : X × (Ici 0 : Set ℝ)).1 = x.1 →
        x ∈ e.source → q ∈ E.source ∧ (E q).1 = (e x).1 ∧
          ((E q).2 : Fin (j + 1) → ℝ) (Fin.last j) = (q : X × (Ici 0 : Set ℝ)).2 ∧
            Fin.init ((E q).2 : Fin (j + 1) → ℝ) = (e x).2 := by
  let ψ := Stratification.prodStratumHomeomorph S.skeleton (Ici 0) j
  let A := (S.strataAtlas j).prod (Ici 0) (G' := smoothGroupoid (lastIn j (Ici (0 : ℝ))))
    fun _ => liftPartial_mem_smoothGroupoid (Ici 0)
  refine ⟨ψ.toOpenPartialHomeomorph.trans (MaximalAtlas.prodChart (Ici 0) e), ?_,
    fun x q hq hx => ?_⟩
  · show _ ∈ (A.comap ψ ψ.isLocalHomeomorph).charts
    unfold MaximalAtlas.comap
    exact MaximalAtlas.subset_generate _ _ ⟨_,
      MaximalAtlas.prodChart_mem_prod (S.strataAtlas j) _ he, fun q hq => hq.2, fun q _ => rfl⟩
  · obtain ⟨⟨p, s⟩, hp⟩ := q
    obtain rfl : p = x.1 := hq
    exact ⟨⟨trivial, ⟨hx, trivial⟩, trivial⟩, rfl,
      Fin.snoc_last (α := fun _ : Fin (j + 1) => ℝ) _ _,
      Fin.init_snoc (α := fun _ : Fin (j + 1) => ℝ) _ _⟩

/-- The product with the open line is the interior of the product with the half line, as oriented
stratified manifolds. -/
theorem prodHalf_open_product {n : ℕ} {X : Type} [TopologicalSpace X]
    (S : Stratification fullSpace n X) :
    ∃ f : X × (univ : Set ℝ) → X × (Ici 0 : Set ℝ), IsOpenEmbedding f ∧
      range f = S.prodHalf.interior ∧ (∀ p, (f p).1 = p.1) ∧
      (∀ p q, (p.2 : ℝ) < q.2 → ((f p).2 : ℝ) < (f q).2) ∧
      ∀ p, S.prodLine.toHalf.IsOrientedIsoAt S.prodHalf f p :=
  ⟨Stratification.expHalf, S.isOpenEmbedding_expHalf, S.range_expHalf, fun _ => rfl,
    fun _ _ h => Real.exp_lt_exp.2 h, S.isOrientedIsoAt_expHalf⟩

theorem mem_twoPoints_chart (b : Bool) :
    Sanity.discreteChart b ∈ Sanity.twoPointsStrat.orientation.charts := by
  show Sanity.discreteChart b ∈ (Sanity.discreteAtlas (degreeGroupoid (fullSpace 0)) Bool).charts
  unfold Sanity.discreteAtlas
  exact MaximalAtlas.subset_generate _ _ ⟨b, rfl⟩

theorem rev_of_positive_points :
    Sanity.twoPointsStrat.rev.orientation ≠ Sanity.twoPointsStrat.orientation := by
  intro h
  let e := Sanity.discreteChart (true : Bool)
  have he : e ∈ Sanity.twoPointsStrat.orientation.charts :=
    mem_twoPoints_chart true
  obtain ⟨e', he', hs, hv⟩ := rev_charts Sanity.twoPointsStrat e he
  rw [h] at he'
  have hmem : e true ∈ (e.symm.trans e').source :=
    ⟨rfl, hs.ge (show e.symm (e true) ∈ e.source from rfl)⟩
  obtain ⟨g, -, A, hA, -⟩ :=
    ((Sanity.twoPointsStrat.orientation.compatible e he e' he').1 _ hmem).2 (by
      show _ ∈ _root_.interior (univ : Set (Fin 0 → ℝ))
      simp)
  have h3 : ((e.symm.trans e') (e true)).1 = -1 := (hv true rfl).1
  have h4 : (e true).1 = 1 := rfl
  rw [h3, h4, ContinuousLinearMap.det, LinearMap.det_eq_one_of_subsingleton] at hA
  simp [sign] at hA
  linarith

theorem ray_sign {X : Type} [TopologicalSpace X] {n : ℕ} (S : Stratification fullSpace n X)
    (x : S.stratum 0) {e : OpenPartialHomeomorph (S.stratum 0) (SignedModel (fullSpace 0))}
    (he : e ∈ (S.strataAtlas 0).charts) (hx : x ∈ e.source)
    (q : S.prodHalf.stratum 1) (hq : (q : X × (Ici 0 : Set ℝ)).1 = x.1)
    (ht : 0 < ((q : X × (Ici 0 : Set ℝ)).2 : ℝ))
    {E : OpenPartialHomeomorph (S.prodHalf.stratum 1) (SignedModel (halfSpace 1))}
    (hE : E ∈ (S.prodHalf.strataAtlas 1).charts) (hqE : q ∈ E.source)
    (hcoord : ∀ᶠ y in 𝓝 q, ((E y).2 : Fin 1 → ℝ) 0 = (y : X × (Ici 0 : Set ℝ)).2) :
    (E q).1 = (e x).1 := by
  obtain ⟨E₀, hE₀, h⟩ := prodHalf_strata_charts S 0 e he
  obtain ⟨hq₀, hs, hlast, -⟩ := h x q hq hx
  let π : S.prodHalf.stratum 1 → S.stratum 0 := fun y =>
    ⟨y.1.1, Stratification.mem_stratumOf_prodSkeleton.1 y.2⟩
  have hπ : Continuous π := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hπq : π q ∈ e.source := by
    rwa [show π q = x from Subtype.ext hq]
  have hI : _root_.interior (halfSpace 1) = lastIn 0 (Ioi 0) := by
    rw [show halfSpace 1 = lastIn 0 (Ici 0) from rfl, interior_lastIn, interior_Ici]
  have hint : ((E₀ q).2 : Fin 1 → ℝ) ∈ _root_.interior (halfSpace 1) :=
    hI.superset (lt_of_lt_of_eq ht hlast.symm)
  refine (Sanity.sign_eq_of_coordinates_eq S.prodHalf hE₀ hE hq₀ hqE hint ?_).trans hs
  filter_upwards [hcoord, hπ.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hπq)]
    with y hy hy'
  refine Subtype.ext (funext fun i => ?_)
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  exact hy.trans (h (π y) y rfl hy').2.2.1.symm

/-- A negative point times the half line is the half line pointing back. -/
theorem negative_point_half_line (a b : ℤˣ)
    (q : (Sanity.markedStrat (-1) a b).prodHalf.stratum 1)
    (ht : 0 < ((q : ℝ × (Ici 0 : Set ℝ)).2 : ℝ))
    {E : OpenPartialHomeomorph ((Sanity.markedStrat (-1) a b).prodHalf.stratum 1)
      (SignedModel (halfSpace 1))}
    (hE : E ∈ ((Sanity.markedStrat (-1) a b).prodHalf.strataAtlas 1).charts) (hqE : q ∈ E.source)
    (hcoord : ∀ᶠ y in 𝓝 q, ((E y).2 : Fin 1 → ℝ) 0 = (y : ℝ × (Ici 0 : Set ℝ)).2) :
    (E q).1 = -1 :=
  ray_sign _ ⟨q.1.1, Stratification.mem_stratumOf_prodSkeleton.1 q.2⟩
    (Sanity.mem_singleChart (Sanity.pointChart (-1)) fun _ => mem_univ _) (mem_univ _) q rfl ht
    hE hqE hcoord

/-- In the collar of a reversed positive point the ray points back. -/
theorem reversed_point_half_line (a b : ℤˣ)
    (q : (Sanity.markedStrat 1 a b).rev.prodHalf.stratum 1)
    (ht : 0 < ((q : ℝ × (Ici 0 : Set ℝ)).2 : ℝ))
    {E : OpenPartialHomeomorph ((Sanity.markedStrat 1 a b).rev.prodHalf.stratum 1)
      (SignedModel (halfSpace 1))}
    (hE : E ∈ ((Sanity.markedStrat 1 a b).rev.prodHalf.strataAtlas 1).charts)
    (hqE : q ∈ E.source)
    (hcoord : ∀ᶠ y in 𝓝 q, ((E y).2 : Fin 1 → ℝ) 0 = (y : ℝ × (Ici 0 : Set ℝ)).2) :
    (E q).1 = -1 := by
  obtain ⟨e, he, h⟩ := rev_strata_charts (Sanity.markedStrat 1 a b) 0 _
    (Sanity.mem_singleChart (Sanity.pointChart 1) fun _ => mem_univ _)
  let x : (Sanity.markedStrat 1 a b).rev.stratum 0 :=
    ⟨q.1.1, Stratification.mem_stratumOf_prodSkeleton.1 q.2⟩
  obtain ⟨hx, hs, -⟩ := h x (mem_univ _)
  exact (ray_sign _ x he hx q rfl ht hE hqE hcoord).trans hs

end OrientedStratified.OperationsSanity

end
