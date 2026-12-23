/-
Tests for pointed diagrams, their generators, admissibility and data for nearly symmetric
structures.
-/
import Canon.FloerAnalysis.Diagram
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.Lemmas.FurtherTheory.SymmetricProduct.TotallyRealTori
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.OffPoint
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints
import Canon.Lemmas.FloerAnalysis.Grid.TorusAdmissible
import Canon.Lemmas.FloerAnalysis.Grid.TorusStates
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.HeegaardFloer.ConjugatePath
import Canon.Lemmas.HeegaardFloer.ShearMean
import Canon.Lemmas.HeegaardFloer.TorusShear
import Canon.Lemmas.Surface.TorusType
import Canon.Models.FloerAnalysis.SpherePair
import Canon.Models.FloerAnalysis.TorusBigon
import Canon.Models.FloerAnalysis.TorusCross
import Mathlib.Topology.Perfect

/-!
# Tests for the setting of Floer theory on pointed diagrams

* Examples: the diagram of genus one of the three-sphere on the torus, a diagram of the product of
  the two-sphere and the circle with two bigons, one with two parallel circles, and the sphere with
  two great circles and two basepoints.  They have one, two, no and two generators.
* Properties: `d + 1 = g + k`, at least one basepoint, a circle of one family is no circle of the
  other, the surface cut along one family has `k` pieces, no two basepoints in one, and is connected
  exactly when there are as many circles as the genus; the tori do not fill the symmetric product.
* Recovery: a pointed Heegaard diagram of a manifold with a complex structure and a circle of
  each kind gives a diagram on its surface, admissible exactly when it is.
* Admissible: the first, the second (although it has a non-zero periodic domain) and not the
  third.
* Data: the complex structure is nearly symmetric as soon as the elementary conditions hold; a
  region without a marked point gives no data, nor does the complement of one torus alone; with the
  marked point off the basepoint, or an open set whose closure meets a torus, the data are no
  analytic data.
* The closure: a nearly symmetric path is the complex structure on the closure of `V`, so for
  the complement of the tori, whose closure is everything, it is the complex structure everywhere.
* The basepoints: all data with the closure of `V` off the tori become analytic data when the
  basepoints move inside their regions to marked points, and the generators, the hat differential
  and admissibility stay.
* Paths and genericity: every path is the complex structure at the divisors of the basepoints, a
  sheared path is a path and its mean with the complex structure is none, every structure of a path
  squares to minus one and has both tori totally real; generic means neither every path nor some
  path, and countably many generic properties hold at once.
-/

namespace FloerAnalysis.DiagramSanity

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer TorusCircles TorusCross

/-! ### Examples of diagrams -/

/-- The torus of two angles is a Riemann surface. -/
theorem riemannSurface_angleTorus : RiemannSurface AngleTorus :=
  { toIsManifold := inferInstance, toT2Space := inferInstance }

/-- Example. The diagram of genus one of `S³`: a meridian, a longitude and a basepoint off
them. -/
@[reducible] noncomputable def crossDiagram (w : AngleTorus) (h1 : w.1 ≠ 1) (h2 : w.2 ≠ 1) :
    PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := riemannSurface_angleTorus
  nonemptySurface := ⟨w⟩
  isOfType := Surface.isOfType_torus
  lower := meridianCurve 1
  upper := longitudeCurve 1
  w _ := w
  lower_isSmoothEmbedding := isSmoothEmbedding_meridianCurve 1
  upper_isSmoothEmbedding := isSmoothEmbedding_longitudeCurve 1
  lower_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  upper_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  transverse i j s t _ := velocity_cross 1 1 i j s t
  w_injective := fun m n _ => Subsingleton.elim m n
  w_notMem _ h := h.elim (fun h => h2 (mem_meridian.1 h)) fun h => h1 (mem_longitude.1 h)
  lower_component _ hp := ⟨0, mem_compl_meridian h2 fun h => hp (mem_meridian.2 h),
    fun _ _ => Subsingleton.elim _ _⟩
  upper_component _ hp := ⟨0, mem_compl_longitude h1 fun h => hp (mem_longitude.2 h),
    fun _ _ => Subsingleton.elim _ _⟩

/-- The numbers `-1` and `1` of the circle differ. -/
theorem neg_one_ne_one : (-1 : Circle) ≠ 1 := fun h => by
  have := congrArg Subtype.val h
  norm_num at this

/-- Example. The diagram of `S³` with the basepoint `(-1, -1)`. -/
@[reducible] noncomputable def threeSphere : PointedDiagram :=
  crossDiagram (AngleTorus.mk (-1) (-1)) neg_one_ne_one neg_one_ne_one

/-- A point of the torus of first angle `π / 2` is off the longitudes through `±1`. -/
theorem exp_half_pi_ne : Circle.exp (π / 2) ≠ 1 ∧ Circle.exp (π / 2) ≠ Circle.exp π := by
  constructor <;> intro h <;>
    · have := congrArg (fun u : Circle => (u : ℂ).im) h
      simp [Circle.coe_exp] at this

/-- Example. Two parallel longitudes and a basepoint between them, a diagram of `S² × S¹` without
generators. -/
@[reducible] noncomputable def parallelDiagram : PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := riemannSurface_angleTorus
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  isOfType := Surface.isOfType_torus
  lower := longitudeCurve 1
  upper := longitudeCurve (Circle.exp π)
  w _ := AngleTorus.mk (Circle.exp (π / 2)) 1
  lower_isSmoothEmbedding := isSmoothEmbedding_longitudeCurve 1
  upper_isSmoothEmbedding := isSmoothEmbedding_longitudeCurve _
  lower_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  upper_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  transverse i j s t h := by
    exfalso
    have he : (1 : Circle) = Circle.exp π := congrArg Prod.fst h
    have := congrArg (fun u : Circle => (u : ℂ).re) he
    simp [Circle.coe_exp] at this
    norm_num at this
  w_injective := fun m n _ => Subsingleton.elim m n
  w_notMem _ h := h.elim (fun h => exp_half_pi_ne.1 (mem_longitude.1 h))
    fun h => exp_half_pi_ne.2 (mem_longitude.1 h)
  lower_component _ hp := ⟨0, mem_compl_longitude exp_half_pi_ne.1
    fun h => hp (mem_longitude.2 h), fun _ _ => Subsingleton.elim _ _⟩
  upper_component _ hp := ⟨0, mem_compl_longitude exp_half_pi_ne.2
    fun h => hp (mem_longitude.2 h), fun _ _ => Subsingleton.elim _ _⟩

/-- The basepoint of the two-bigon diagram is off both circles. -/
theorem basepoint_notMem : TorusBigon.basepoint ∉
    Manifold3.circleSet TorusBigon.lowerCurve ∪ Manifold3.circleSet TorusBigon.upperCurve := by
  have h : TorusBigon.basepoint ∈ univ \ (Manifold3.circleSet TorusBigon.lowerCurve ∪
      Manifold3.circleSet TorusBigon.upperCurve) := by
    rw [TorusBigon.basepoint, ← Circle.exp_zero]
    refine TorusBigon.mk_exp_notMem Real.pi_ne_zero ?_ ?_ ?_ <;>
      simp [Real.pi_ne_zero, abs_of_pos Real.pi_pos] <;> linarith [Real.pi_pos]
  exact h.2

/-- Example. The circles `x = 0` and `x = sin y` with a basepoint outside their two bigons, a
diagram of `S² × S¹`. -/
@[reducible] noncomputable def bigonDiagram : PointedDiagram where
  genus := 1
  k := 1
  d := 1
  d_add_one := rfl
  d_pos := one_pos
  Surface := AngleTorus
  riemannSurface := riemannSurface_angleTorus
  nonemptySurface := ⟨TorusBigon.basepoint⟩
  isOfType := Surface.isOfType_torus
  lower := TorusBigon.lowerCurve
  upper := TorusBigon.upperCurve
  w _ := TorusBigon.basepoint
  lower_isSmoothEmbedding := TorusBigon.isSmoothEmbedding_lowerCurve
  upper_isSmoothEmbedding := TorusBigon.isSmoothEmbedding_upperCurve
  lower_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  upper_disjoint := fun i j h => absurd (Subsingleton.elim i j) h
  transverse i j _ _ h := TorusBigon.velocity_cross i j h
  w_injective := fun m n _ => Subsingleton.elim m n
  w_notMem _ := basepoint_notMem
  lower_component _ hp :=
    ⟨0, TorusBigon.basepoint_mem_compl_lower hp, fun m _ => Subsingleton.elim m 0⟩
  upper_component _ hp :=
    ⟨0, TorusBigon.basepoint_mem_compl_upper hp, fun m _ => Subsingleton.elim m 0⟩

/-- Example. Genus one, one basepoint and one circle in each family: `d + 1 = g + k` is met. -/
theorem exists_diagram : ∃ D : PointedDiagram, D.genus = 1 ∧ D.k = 1 ∧ D.d = 1 :=
  ⟨threeSphere, rfl, rfl, rfl⟩

/-! ### Properties of every diagram -/

section Properties

variable (D : PointedDiagram)

/-- The number of circles is the genus plus the number of basepoints less one. -/
theorem d_eq : D.d + 1 = D.genus + D.k ∧ 0 < D.d :=
  ⟨D.d_add_one, D.d_pos⟩

/-- A point off the lower circles forces a basepoint: the surface is not covered by them. -/
theorem k_pos {p : D.Surface} (hp : p ∉ ⋃ i, range (D.lower i)) : 0 < D.k :=
  let ⟨m, _, _⟩ := D.lower_component p hp
  m.pos

/-- Two different basepoints never share a component of the surface without the lower circles,
nor one of the surface without the upper circles. -/
theorem basepoint_notMem_component {m n : Fin D.k} (h : m ≠ n) :
    D.w n ∉ connectedComponentIn (⋃ i, range (D.lower i))ᶜ (D.w m) ∧
      D.w n ∉ connectedComponentIn (⋃ j, range (D.upper j))ᶜ (D.w m) := by
  constructor <;> intro hn
  · exact h ((D.lower_component _ fun hl => D.w_notMem m (Or.inl hl)).unique
      (mem_connectedComponentIn fun hl => D.w_notMem m (Or.inl hl)) hn)
  · exact h ((D.upper_component _ fun hl => D.w_notMem m (Or.inr hl)).unique
      (mem_connectedComponentIn fun hl => D.w_notMem m (Or.inr hl)) hn)

/-- The surface without the lower circles has `k` components, and so has the surface without the
upper circles. -/
theorem card_components :
    Nat.card (ConnectedComponents ↥(⋃ i, range (D.lower i))ᶜ) = D.k ∧
      Nat.card (ConnectedComponents ↥(⋃ j, range (D.upper j))ᶜ) = D.k := by
  have key : ∀ s : Set D.Surface, (∀ m, D.w m ∈ s) →
      (∀ p ∈ s, ∃! m, D.w m ∈ connectedComponentIn s p) →
      Nat.card (ConnectedComponents s) = D.k := by
    intro s hw h
    refine (Nat.card_eq_of_bijective
      (fun m => ConnectedComponents.mk (⟨D.w m, hw m⟩ : s)) ⟨fun m n e => ?_, fun c => ?_⟩).symm.trans
      (Nat.card_fin _)
    · refine (h _ (hw n)).unique ?_ (mem_connectedComponentIn (hw n))
      rw [connectedComponentIn_eq_image (hw n)]
      exact ⟨_, ConnectedComponents.coe_eq_coe'.1 e, rfl⟩
    · obtain ⟨⟨p, hp⟩, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨m, hm, -⟩ := h p hp
      rw [connectedComponentIn_eq_image hp] at hm
      obtain ⟨q, hq, e⟩ := hm
      exact ⟨m, ConnectedComponents.coe_eq_coe'.2 (by rwa [show q = ⟨D.w m, hw m⟩ from Subtype.ext e] at hq)⟩
  exact ⟨key _ (fun m hm => D.w_notMem m (Or.inl hm)) D.lower_component,
    key _ (fun m hm => D.w_notMem m (Or.inr hm)) D.upper_component⟩

/-- The surface without the circles of a family is connected exactly when there are as many
circles as the genus: then they are the attaching circles of a handlebody. -/
theorem isConnected_compl_iff :
    (IsConnected (⋃ i, range (D.lower i))ᶜ ↔ D.d = D.genus) ∧
      (IsConnected (⋃ j, range (D.upper j))ᶜ ↔ D.d = D.genus) := by
  have hd := D.d_add_one
  have hk := DomainDetermines.one_le_k D
  have key : ∀ s : Set D.Surface, (∀ m, D.w m ∈ s) →
      (∀ p ∈ s, ∃! m, D.w m ∈ connectedComponentIn s p) → (IsConnected s ↔ D.d = D.genus) := by
    refine fun s hw h => ⟨fun ⟨_, hs⟩ => ?_, fun e => ⟨⟨_, hw ⟨0, hk⟩⟩,
      isPreconnected_of_forall (D.w ⟨0, hk⟩) fun p hp => ?_⟩⟩
    · have : Subsingleton (Fin D.k) := ⟨fun m n => (h _ (hw m)).unique
        (mem_connectedComponentIn (hw m))
        (hs.subset_connectedComponentIn (hw m) subset_rfl (hw n))⟩
      have := Fin.subsingleton_iff_le_one.1 this
      omega
    · obtain ⟨m, hm, -⟩ := h p hp
      rw [show m = ⟨0, hk⟩ from Fin.ext (by have := m.2; simp; omega)] at hm
      exact ⟨_, connectedComponentIn_subset s p, hm, mem_connectedComponentIn hp,
        isPreconnected_connectedComponentIn⟩
  exact ⟨key _ (fun m hm => D.w_notMem m (Or.inl hm)) D.lower_component,
    key _ (fun m hm => D.w_notMem m (Or.inr hm)) D.upper_component⟩

/-- With two basepoints or more the lower circles separate the surface. -/
theorem not_isPreconnected_compl_lower (h : 2 ≤ D.k) :
    ¬ IsPreconnected (⋃ i, range (D.lower i))ᶜ := fun hc => by
  refine (basepoint_notMem_component D (m := ⟨0, by omega⟩) (n := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff])).1 (hc.subset_connectedComponentIn ?_ subset_rfl ?_) <;>
    exact fun hl => D.w_notMem _ (Or.inl hl)

/-- Non-example. A circle of one family is no circle of the other: it is not transverse to
itself. -/
theorem lower_ne_upper (i j : Fin D.d) : D.lower i ≠ D.upper j := fun h => by
  refine D.transverse i j 1 1 (congrFun h 1) ?_
  rw [h, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The velocities of the two circles do not vanish at their common points. -/
theorem velocity_ne_zero {i j : Fin D.d} {s t : Circle} (h : D.lower i s = D.upper j t) :
    velocity (D.lower i) s ≠ 0 ∧ velocity (D.upper j) t ≠ 0 := by
  have := D.transverse i j s t h
  constructor <;> intro h0 <;> simp [h0] at this

/-- The tori do not fill the symmetric product: a tuple of basepoints is on neither of them. -/
theorem exists_notMem_tori : ∃ x, x ∉ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper) := by
  let m : Fin D.k := ⟨0, DomainDetermines.one_le_k D⟩
  refine ⟨SymmetricProductSpace.mk fun _ => D.w m, ?_⟩
  rintro (⟨r, hr, he⟩ | ⟨r, hr, he⟩) <;>
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 he <;>
    have h : D.w m = r (σ ⟨0, D.d_pos⟩) := congrFun hσ ⟨0, D.d_pos⟩
  · exact D.w_notMem m (Or.inl (mem_iUnion.2 ⟨_, h ▸ hr (σ ⟨0, D.d_pos⟩)⟩))
  · exact D.w_notMem m (Or.inr (mem_iUnion.2 ⟨_, h ▸ hr (σ ⟨0, D.d_pos⟩)⟩))

/-- The surface is compact and connected. -/
theorem compact_connected : CompactSpace D.Surface ∧ ConnectedSpace D.Surface :=
  ⟨inferInstance, inferInstance⟩

end Properties

/-! ### Generators -/

/-- With one circle in each family the generators are the common points of the two circles. -/
theorem mem_torus_inter_iff {S : Type*} [TopologicalSpace S] (a b : Fin 1 → Set S)
    (x : SymmetricProductSpace S 1) :
    x ∈ torus a ∩ torus b ↔ ∃ q ∈ a 0 ∩ b 0, SymmetricProductSpace.mk (fun _ => q) = x := by
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, r, hr, he⟩
    obtain rfl := TorusModel.mk_injective he
    exact ⟨r 0, ⟨hp 0, hr 0⟩, congrArg SymmetricProductSpace.mk
      (funext fun i => congrArg r (Subsingleton.elim 0 i))⟩
  · rintro ⟨q, ⟨ha, hb⟩, rfl⟩
    exact ⟨⟨fun _ => q, fun k => by rw [Subsingleton.elim k 0]; exact ha, rfl⟩,
      ⟨fun _ => q, fun k => by rw [Subsingleton.elim k 0]; exact hb, rfl⟩⟩

/-- The generators are counted by the common points of the two circles. -/
theorem card_eq {S : Type*} [TopologicalSpace S] (a b : Fin 1 → Set S) {n : ℕ}
    (h : (a 0 ∩ b 0).ncard = n) : Nat.card ↥(torus a ∩ torus b) = n := by
  rw [Nat.card_coe_set_eq, ← h, ← Set.ncard_image_of_injective (a 0 ∩ b 0)
    (f := fun q => SymmetricProductSpace.mk fun _ : Fin 1 => q)
    fun q q' hq => congrFun (TorusModel.mk_injective hq) 0]
  congr 1
  ext x
  rw [mem_torus_inter_iff]
  rfl

/-- The diagram of `S³` has one generator. -/
theorem card_generator_threeSphere : Nat.card threeSphere.Generator = 1 := by
  refine card_eq _ _ (Set.ncard_eq_one.2 ⟨AngleTorus.mk 1 1, ?_⟩)
  ext q
  simp only [Function.comp_apply, mem_inter_iff, mem_range_meridianCurve, mem_range_longitudeCurve,
    mem_singleton_iff]
  exact ⟨fun h => Prod.ext h.2 h.1, fun h => h ▸ ⟨rfl, rfl⟩⟩

/-- The parallel diagram has no generator. -/
theorem card_generator_parallelDiagram : Nat.card parallelDiagram.Generator = 0 := by
  refine card_eq _ _ ?_
  rw [show ((range ∘ longitudeCurve 1) 0 ∩ (range ∘ longitudeCurve (Circle.exp π)) 0 :
      Set AngleTorus) = ∅
    from Set.eq_empty_of_forall_notMem fun q hq => by
      have h1 : q.1 = 1 := mem_range_longitudeCurve.1 hq.1
      have h2 : q.1 = Circle.exp π := mem_range_longitudeCurve.1 hq.2
      have := congrArg (fun u : Circle => (u : ℂ).re) (h1.symm.trans h2)
      simp [Circle.coe_exp] at this
      norm_num at this]
  exact Set.ncard_empty _

/-- The two-bigon diagram has two generators. -/
theorem card_generator_bigonDiagram : Nat.card bigonDiagram.Generator = 2 := by
  refine card_eq _ _ (Set.ncard_eq_two.2
    ⟨AngleTorus.mk 1 1, AngleTorus.mk 1 (-1), fun h => neg_one_ne_one (congrArg Prod.snd h).symm,
      ?_⟩)
  ext q
  simp only [Function.comp_apply, mem_inter_iff, mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, v, hv⟩
    have h1 : q.1 = 1 := (congrArg Prod.fst hu).symm
    have h2 : q.1 = Circle.exp (v : ℂ).im := (congrArg Prod.fst hv).symm
    have hv2 : v = q.2 := congrArg Prod.snd hv
    subst hv2
    have hle := abs_le.1 ((Complex.abs_im_le_norm (q.2 : ℂ)).trans_eq (Circle.norm_coe _))
    have him : (q.2 : ℂ).im = 0 := by
      have h3 := congrArg (fun u : Circle => (u : ℂ).arg) (h2.symm.trans h1)
      simp only [Circle.arg_exp (show -π < (q.2 : ℂ).im by linarith [Real.pi_gt_three])
        (show (q.2 : ℂ).im ≤ π by linarith [Real.pi_gt_three])] at h3
      simpa using h3
    have hn := Circle.normSq_coe q.2
    rw [Complex.normSq_apply, him] at hn
    rcases mul_self_eq_one_iff.1 (show (q.2 : ℂ).re * (q.2 : ℂ).re = 1 by linarith) with h | h
    · exact Or.inl (Prod.ext h1 (Circle.ext (Complex.ext h him)))
    · refine Or.inr (Prod.ext h1 (Circle.ext (Complex.ext ?_ ?_)))
      · show (q.2 : ℂ).re = ((-1 : Circle) : ℂ).re
        simpa using h
      · show (q.2 : ℂ).im = ((-1 : Circle) : ℂ).im
        simpa using him
  · rintro (rfl | rfl) <;>
      exact ⟨⟨_, rfl⟩, ⟨_, Prod.ext (by simp [TorusBigon.upperCurve, AngleTorus.mk]) rfl⟩⟩

/-- Every generator lies on both tori, and is a tuple with one point on each lower circle. -/
theorem generator_exists_tuple (D : PointedDiagram) (x : D.Generator) :
    ∃ p q : Fin D.d → D.Surface, (∀ i, p i ∈ range (D.lower i)) ∧
      (∀ j, q j ∈ range (D.upper j)) ∧ SymmetricProductSpace.mk p = x.1 ∧
      SymmetricProductSpace.mk q = x.1 :=
  let ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  ⟨p, q, hp, hq, hpx, hqx⟩

/-- With `n` circles in each family the matchings are unordered and arbitrary: a grid diagram
of size `n` has `n!` generators, one for each permutation. -/
theorem card_generator_gridDiagram {n : ℕ} (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    Nat.card (Grid.torusDiagram G hn).Generator = n.factorial := by
  refine (Nat.card_congr (Grid.gridGenerators n).symm).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Transversality leaves only finitely many generators in every diagram. -/
theorem finite_generator (D : PointedDiagram) : Finite D.Generator :=
  D.finite_generator

/-! ### Admissibility -/

/-- The diagram of `S³` is admissible. -/
theorem isAdmissible_threeSphere : threeSphere.IsAdmissible :=
  isAdmissibleDiagram_cross neg_one_ne_one neg_one_ne_one ⟨0, rfl⟩

/-- The two-bigon diagram is admissible. -/
theorem isAdmissible_bigonDiagram : bigonDiagram.IsAdmissible :=
  TorusBigon.isAdmissibleDiagram.mono (singleton_subset_iff.2 ⟨0, rfl⟩)

/-- A grid diagram is admissible when the periodic domains vanish at all of its `n` basepoints. -/
theorem isAdmissible_gridDiagram {n : ℕ} (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    (Grid.torusDiagram G hn).IsAdmissible :=
  Grid.isAdmissible_torusDiagram G hn

/-- The two-bigon diagram has a non-zero periodic domain that vanishes at the basepoint. -/
theorem exists_periodicDomain_bigonDiagram :
    ∃ φ : AngleTorus → ℤ, Manifold3.IsPeriodicDomain univ
      (Manifold3.circleSet TorusBigon.lowerCurve) (Manifold3.circleSet TorusBigon.upperCurve)
      (range bigonDiagram.w) φ ∧ φ TorusBigon.bigonPoint = 1 := by
  refine ⟨TorusBigon.weight, ⟨TorusBigon.isPeriodicDomain_weight.1, ?_,
    TorusBigon.isPeriodicDomain_weight.2.2⟩, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact TorusBigon.isPeriodicDomain_weight.2.1 _ rfl
  · have h3 := Real.pi_gt_three
    have ha : TorusBigon.angle TorusBigon.bigonPoint = 1 / 2 :=
      Circle.arg_exp (by linarith) (by linarith)
    have hh : TorusBigon.height TorusBigon.bigonPoint = 1 := by
      simp [TorusBigon.height, TorusBigon.bigonPoint, AngleTorus.mk, Circle.coe_exp]
    norm_num [TorusBigon.weight, ha, hh]

/-- Non-example. The parallel diagram is not admissible. -/
theorem not_isAdmissible_parallelDiagram : ¬ parallelDiagram.IsAdmissible := fun h => by
  refine TorusCircles.not_isAdmissibleDiagram ?_
  have e : range parallelDiagram.w = {AngleTorus.mk (Circle.exp (π / 2)) 1} := by
    show range (fun _ : Fin 1 => AngleTorus.mk (Circle.exp (π / 2)) 1) = _
    exact range_const
  exact e ▸ h

/-- Admissible means that every non-zero periodic domain takes both signs. -/
theorem isAdmissible_iff (D : PointedDiagram) :
    D.IsAdmissible ↔ ∀ φ : D.Surface → ℤ,
      Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
        (range D.w) φ →
      (∃ y ∈ univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper), φ y ≠ 0) →
        (∃ y ∈ univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper), 0 < φ y) ∧
          ∃ y ∈ univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper), φ y < 0 :=
  Manifold3.isAdmissibleDiagram_iff_exists_pos_and_neg

/-! ### Data for nearly symmetric structures -/

/-- The elementary conditions on marked points, open set and metric give a nearly symmetric
structure: the complex structure of the symmetric product. -/
theorem exists_isNearlySymmetric_iff (D : PointedDiagram) (B : Set D.Surface)
    (V : Set (SymmetricProductSpace D.Surface D.d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p) :
    (∃ J, IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) B V g J) ↔
      IsNearlySymmetric.Data SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) B V g :=
  ⟨fun ⟨_, h⟩ => h.1,
    fun h => ⟨_, h, ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.2.2.2.1 _⟩⟩

/-- The corner set has its closure off both tori. -/
theorem disjoint_closure_cornerSet :
    Disjoint (closure TorusShear.cornerSet)
      (torus (range ∘ meridianCurve 1) ∪ torus (range ∘ longitudeCurve 1)) := by
  have hc : ∀ f : AngleTorus → Circle, Continuous f → IsClosed {p : Fin 1 → AngleTorus |
      (f (p 0) : ℂ).re ≤ -1 / 2} := fun f hf =>
    isClosed_le (Complex.continuous_re.comp (continuous_subtype_val.comp
      (hf.comp (continuous_apply 0)))) continuous_const
  have hK : IsClosed ((SymmetricProductSpace.mk : (Fin 1 → AngleTorus) → _) ''
      ({p | ((p 0).1 : ℂ).re ≤ -1 / 2} ∩ {p | ((p 0).2 : ℂ).re ≤ -1 / 2})) :=
    ((((hc _ AngleTorus.continuous_fst).inter (hc _ AngleTorus.continuous_snd)).isCompact).image
      SymmetricProductSpace.mk.continuous).isClosed
  refine Disjoint.mono_left (closure_minimal ?_ hK) (disjoint_left.2 ?_)
  · rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    exact ⟨p, ⟨h1.le, h2.le⟩, rfl⟩
  · rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩ (⟨r, hr, he⟩ | ⟨r, hr, he⟩) <;>
      obtain rfl := TorusModel.mk_injective he
    · have h : (r 0).2 = 1 := mem_range_meridianCurve.1 (hr 0)
      rw [mem_ofPred_eq, h] at h2
      norm_num at h2
    · have h : (r 0).1 = 1 := mem_range_longitudeCurve.1 (hr 0)
      rw [mem_ofPred_eq, h] at h1
      norm_num at h1

/-- The meridian and the longitude through `(1, 1)` are the curves of the shear model. -/
theorem curves_eq :
    (range ∘ meridianCurve 1) = TorusShear.alphaCurve ∧ (range ∘ longitudeCurve 1) = TorusShear.betaCurve :=
  ⟨funext fun _ => Set.ext fun _ => mem_range_meridianCurve,
    funext fun _ => Set.ext fun _ => mem_range_longitudeCurve⟩

/-- Example. Data for the diagram of `S³` with any basepoint: the marked point `(-1, -1)`, its
neighbourhood and the flat metric. -/
@[reducible] noncomputable def crossData (w : AngleTorus) (h1 : w.1 ≠ 1) (h2 : w.2 ≠ 1) :
    NearlySymmetricData (crossDiagram w h1 h2) where
  marked := TorusShear.markedPoint
  nearDiagonal := TorusShear.cornerSet
  metric := AngleTorus.flatMetric
  isData := curves_eq.1.symm ▸ curves_eq.2.symm ▸ GenericPathSanity.isNearlySymmetric_torus.1.1
  meetsEveryRegion := curves_eq.1.symm ▸ curves_eq.2.symm ▸
    GenericPathSanity.isNearlySymmetric_torus.2

/-- Example. Analytic data for the diagram of `S³`: its basepoint is the marked point. -/
@[reducible] noncomputable def threeSphereData : AnalyticData threeSphere where
  toNearlySymmetricData := crossData _ neg_one_ne_one neg_one_ne_one
  disjoint_closure := disjoint_closure_cornerSet
  w_mem _ := rfl

/-- Non-example. With the basepoint elsewhere, the same data are no analytic data. -/
theorem not_exists_analyticData_of_ne {w : AngleTorus} (h1 : w.1 ≠ 1) (h2 : w.2 ≠ 1)
    (hw : w ≠ AngleTorus.mk (-1) (-1)) :
    ¬ ∃ A : AnalyticData (crossDiagram w h1 h2), A.toNearlySymmetricData = crossData w h1 h2 := by
  rintro ⟨A, hA⟩
  have hm := A.w_mem 0
  rw [show A.marked = TorusShear.markedPoint from congrArg NearlySymmetricData.marked hA] at hm
  exact hw hm

/-- Such a basepoint exists: `(i, i)`. -/
theorem exists_ne_neg_one :
    ∃ w : AngleTorus, w.1 ≠ 1 ∧ w.2 ≠ 1 ∧ w ≠ AngleTorus.mk (-1) (-1) := by
  refine ⟨AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp (π / 2)), exp_half_pi_ne.1,
    exp_half_pi_ne.1, fun h => ?_⟩
  have := congrArg (fun q : AngleTorus => (q.1 : ℂ).im) h
  simp [AngleTorus.mk, Circle.coe_exp] at this

/-- Non-example. The basepoint alone does not mark every region of the two-bigon diagram. -/
theorem marked_ne_basepoint (A : NearlySymmetricData bigonDiagram) :
    A.marked ≠ {TorusBigon.basepoint} := by
  intro hA
  obtain ⟨φ, hφ, h1⟩ := exists_periodicDomain_bigonDiagram
  have hset : (⋃ k, (range ∘ bigonDiagram.lower) k ∪ (range ∘ bigonDiagram.upper) k)ᶜ =
      univ \ (Manifold3.circleSet TorusBigon.lowerCurve ∪
        Manifold3.circleSet TorusBigon.upperCurve) := by
    rw [iUnion_union_distrib, compl_eq_univ_sdiff]
    rfl
  have hb : TorusBigon.bigonPoint ∈ univ \ (Manifold3.circleSet TorusBigon.lowerCurve ∪
      Manifold3.circleSet TorusBigon.upperCurve) := by
    refine TorusBigon.mk_exp_notMem (by norm_num) ?_ ?_ ?_ <;>
      norm_num [abs_of_pos] <;> linarith [Real.pi_gt_three]
  obtain ⟨z, hz, hz'⟩ := A.meetsEveryRegion TorusBigon.bigonPoint (by
    rw [← mem_compl_iff, hset]; exact hb)
  rw [hA, mem_singleton_iff] at hz
  rw [hz, hset] at hz'
  have h := hφ.1 _ hb _ hz'
  rw [h1, hφ.2.1 _ ⟨0, rfl⟩] at h
  exact zero_ne_one h

/-- The largest open set off the two tori of the diagram of `S³`. -/
noncomputable def largeSet : Set (SymmetricProductSpace AngleTorus 1) :=
  (torus (range ∘ meridianCurve 1) ∪ torus (range ∘ longitudeCurve 1))ᶜ

/-- Non-example. The complement of the tori is the open set of data for nearly symmetric
structures, as Definition 3.1 allows, but of no analytic data: its closure contains the
crossing. -/
theorem largeSet_not_data :
    (∃ J, IsNearlySymmetric (range ∘ meridianCurve 1) (range ∘ longitudeCurve 1) TorusShear.markedPoint
      largeSet AngleTorus.flatMetric J) ∧
      (∃ A : NearlySymmetricData threeSphere, A.nearDiagonal = largeSet) ∧
      ∀ A : AnalyticData threeSphere, A.nearDiagonal ≠ largeSet := by
  obtain ⟨hfin, hoff, -⟩ := (crossData (AngleTorus.mk (-1) (-1)) neg_one_ne_one
    neg_one_ne_one).isData
  have hclosed : ∀ a : Fin 1 → Circle → AngleTorus, (∀ k, Continuous (a k)) →
      IsClosed (torus (range ∘ a)) := fun a ha => by
    refine (IsCompact.image ?_ SymmetricProductSpace.mk.continuous).isClosed
    simpa [Set.pi] using isCompact_univ_pi fun k => isCompact_range (ha k)
  have hd : IsNearlySymmetric.Data SymmetricProductSpace.mk (range ∘ meridianCurve 1)
      (range ∘ longitudeCurve 1) TorusShear.markedPoint largeSet AngleTorus.flatMetric := by
    refine ⟨hfin, hoff, ((hclosed _ fun k => (isSmoothEmbedding_meridianCurve 1 k).isEmbedding.continuous
      ).union (hclosed _ fun k => (isSmoothEmbedding_longitudeCurve 1 k).isEmbedding.continuous
      )).isOpen_compl, ?_, ?_, disjoint_compl_left, AngleTorus.flatMetric_mul_I⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact absurd (Function.injective_of_subsingleton p) hp
    · rintro _ ⟨p, ⟨k, hk⟩, rfl⟩ (⟨r, hr, he⟩ | ⟨r, hr, he⟩) <;>
        obtain rfl := TorusModel.mk_injective he
      · have h : (r k).2 = 1 := mem_range_meridianCurve.1 (hr k)
        rw [show r k = AngleTorus.mk (-1) (-1) from hk] at h
        exact neg_one_ne_one h
      · have h : (r k).1 = 1 := mem_range_longitudeCurve.1 (hr k)
        rw [show r k = AngleTorus.mk (-1) (-1) from hk] at h
        exact neg_one_ne_one h
  refine ⟨(exists_isNearlySymmetric_iff threeSphere _ _ _).2 hd,
    ⟨⟨TorusShear.markedPoint, largeSet, AngleTorus.flatMetric, hd,
      (crossData (AngleTorus.mk (-1) (-1)) neg_one_ne_one neg_one_ne_one).meetsEveryRegion⟩, rfl⟩,
    fun A hA => ?_⟩
  have hlim : Filter.Tendsto
      (fun n : ℕ => SymmetricProductSpace.mk fun _ : Fin 1 =>
        AngleTorus.mk (Circle.exp (1 / ((n : ℝ) + 1))) (Circle.exp (1 / ((n : ℝ) + 1))))
      Filter.atTop (𝓝 (SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.mk 1 1)) := by
    have hc : Continuous fun t : ℝ => SymmetricProductSpace.mk fun _ : Fin 1 =>
        AngleTorus.mk (Circle.exp t) (Circle.exp t) :=
      SymmetricProductSpace.mk.continuous.comp (continuous_pi fun _ =>
        AngleTorus.continuous_mk Circle.exp.continuous Circle.exp.continuous)
    have h0 := (hc.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [Circle.exp_zero] at h0
    exact h0
  refine disjoint_left.1 A.disjoint_closure (mem_closure_of_tendsto hlim
    (Filter.Eventually.of_forall fun n => ?_))
    (Or.inl ⟨fun _ => AngleTorus.mk 1 1, fun k => (mem_range_meridianCurve (i := (k : Fin 1))).2 rfl, rfl⟩)
  rw [hA]
  have ht : (0 : ℝ) < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; simp⟩
  have hne : Circle.exp (1 / ((n : ℝ) + 1)) ≠ 1 := fun h => by
    have := congrArg (fun u : Circle => (u : ℂ).arg) h
    simp only [Circle.arg_exp (show -π < _ by linarith [Real.pi_pos])
      (show 1 / ((n : ℝ) + 1) ≤ π by linarith [Real.pi_gt_three])] at this
    simp at this
    linarith
  rintro (⟨r, hr, he⟩ | ⟨r, hr, he⟩) <;> obtain rfl := TorusModel.mk_injective he
  · exact hne (mem_range_meridianCurve.1 (hr 0))
  · exact hne (mem_range_longitudeCurve.1 (hr 0))

/-- Non-example. The complement of one torus alone is the open set of no data of the diagram of
`S³`. -/
theorem compl_torus_not_data (A : NearlySymmetricData threeSphere) :
    A.nearDiagonal ≠ (torus (range ∘ meridianCurve 1))ᶜ ∧
      A.nearDiagonal ≠ (torus (range ∘ longitudeCurve 1))ᶜ := by
  obtain ⟨-, -, -, -, -, hT, -⟩ := A.isData
  constructor <;> intro h <;> rw [h] at hT
  · refine disjoint_left.1 hT ?_
      (Or.inr ⟨fun _ => AngleTorus.mk 1 (-1), fun _ => ⟨-1, rfl⟩, rfl⟩)
    rintro ⟨r, hr, he⟩
    obtain rfl := TorusModel.mk_injective he
    exact neg_one_ne_one (mem_range_meridianCurve.1 (hr 0))
  · refine disjoint_left.1 hT ?_
      (Or.inl ⟨fun _ => AngleTorus.mk (-1) 1, fun _ => ⟨-1, rfl⟩, rfl⟩)
    rintro ⟨r, hr, he⟩
    obtain rfl := TorusModel.mk_injective he
    exact neg_one_ne_one (mem_range_longitudeCurve.1 (hr 0))

/-- A nearly symmetric path is the complex structure on the closure of `V`, not only on `V`. -/
theorem eq_I_of_mem_closure {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hI : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      (complexStructurePath (SymmetricProductSpace S d)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : SymmetricProductSpace S d} (hx : x ∈ closure V)
    (v : Fin d → ℂ) : J s x v = Complex.I • v := by
  set e := trivializationAt (Fin d → ℂ)
    (TangentSpace 𝓘(ℝ, Fin d → ℂ) : SymmetricProductSpace S d → Type _) x
  let pr := Bundle.TotalSpace.proj (F := Fin d → ℂ)
    (E := (TangentSpace 𝓘(ℝ, Fin d → ℂ) : SymmetricProductSpace S d → Type _))
  have hc : ∀ K : ℝ → ∀ p : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) p,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g K →
      ContinuousOn (fun a => (e ⟨pr a, K s (pr a) a.2⟩).2) (pr ⁻¹' e.baseSet) := fun K hK => by
    refine continuous_snd.comp_continuousOn (e.continuousOn_toFun.comp ?_ fun a ha =>
      e.mem_source.2 ha)
    exact (hK.1.2.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
      ⟨hs, trivial⟩).continuousOn
  have hU : IsOpen (pr ⁻¹' e.baseSet) :=
    e.open_baseSet.preimage (FiberBundle.continuous_proj (Fin d → ℂ) _)
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hmem : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) ∈
      pr ⁻¹' e.baseSet ∩ closure (pr ⁻¹' e.baseSet ∩ pr ⁻¹' V) :=
    ⟨hxe, hU.inter_closure ⟨hxe,
      (FiberBundle.isOpenMap_proj (Fin d → ℂ) _).preimage_closure_subset_closure_preimage hx⟩⟩
  have heq : EqOn (fun a => (e ⟨pr a, J s (pr a) a.2⟩).2)
      (fun a => (e ⟨pr a, complexStructurePath (SymmetricProductSpace S d) s (pr a) a.2⟩).2)
      (pr ⁻¹' e.baseSet ∩ pr ⁻¹' V) := fun a ha => by
    simp only [hJ.2.1 s hs _ ha.2 a.2, hI.2.1 s hs _ ha.2 a.2]
  have h := EqOn.of_subset_closure heq ((hc J hJ).mono inter_subset_left)
    ((hc _ hI).mono inter_subset_left) (t := pr ⁻¹' e.baseSet ∩ closure (pr ⁻¹' e.baseSet ∩ pr ⁻¹' V))
    (subset_inter inter_subset_left subset_closure) inter_subset_right hmem
  exact Bundle.TotalSpace.mk_inj.1 (e.injOn (e.mem_source.2 hxe) (e.mem_source.2 hxe)
    (Prod.ext (by simp [e.mem_source, hxe]) h))

/-- Without the condition on the closure there would be nothing to perturb: for the complement of
the tori every nearly symmetric path is the complex structure at every point. -/
theorem largeSet_path_eq_I
    {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk largeSet AngleTorus.flatMetric J)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : SymmetricProductSpace AngleTorus 1) (v : Fin 1 → ℂ) :
    J s x v = Complex.I • v := by
  refine eq_I_of_mem_closure hJ
    (GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath largeSet_not_data.1) hs ?_ v
  have hd : Dense {p : Fin 1 → AngleTorus | (p 0).1 ≠ 1 ∧ (p 0).2 ≠ 1} := by
    have : Nontrivial Circle := ⟨⟨-1, 1, neg_one_ne_one⟩⟩
    have h1 : Dense ({1}ᶜ : Set Circle) := dense_compl_singleton 1
    have h2 : Dense (({1}ᶜ : Set Circle) ×ˢ ({1}ᶜ : Set Circle)) := h1.prod h1
    exact h2.preimage (isOpenMap_eval 0)
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  refine map_mem_closure SymmetricProductSpace.mk.continuous (hd p) fun q hq => ?_
  rintro (⟨r, hr, he⟩ | ⟨r, hr, he⟩) <;> obtain rfl := TorusModel.mk_injective he
  · exact hq.2 (mem_range_meridianCurve.1 (hr 0))
  · exact hq.1 (mem_range_longitudeCurve.1 (hr 0))

/-- That the basepoints are marked loses nothing: moved inside their regions to marked points
they give analytic data with the same marked points and open set, on a diagram with the same hat
differential that is admissible exactly when the first is. -/
theorem exists_analyticData_moved {D : PointedDiagram} (A : NearlySymmetricData D)
    (hV : Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    ∃ (w' : Fin D.k → D.Surface) (hw' : ∀ i, w' i ∈
        connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i))
      (A' : AnalyticData (FloerAnalysis.Grid.moveBasepoints D w' hw')),
      A'.marked = A.marked ∧ A'.nearDiagonal = A.nearDiagonal ∧
        (∀ J, (FloerAnalysis.Grid.moveBasepoints D w' hw').hatDifferential J =
          D.hatDifferential J) ∧
        ((FloerAnalysis.Grid.moveBasepoints D w' hw').IsAdmissible ↔ D.IsAdmissible) := by
  obtain ⟨w', hm, hw'⟩ := FloerAnalysis.Grid.exists_marked_mem_region D A
  exact ⟨w', hw', ⟨⟨A.marked, A.nearDiagonal, A.metric, A.isData,
    A.meetsEveryRegion⟩, hV, hm⟩, rfl, rfl,
    FloerAnalysis.Grid.hatDifferential_moveBasepoints D w' hw',
    FloerAnalysis.Grid.isAdmissible_moveBasepoints D w' hw'⟩

/-- A grid diagram of any size has analytic data: with two circles or more in a family the open
set contains a non-empty diagonal and still stays away from both tori. -/
theorem exists_analyticData_gridDiagram {n : ℕ} (G : _root_.Grid.Diagram n) (hn : n ≠ 0) :
    Nonempty (AnalyticData (Grid.torusDiagram G hn)) :=
  let ⟨A, _⟩ := Grid.exists_analyticData G hn
  ⟨A⟩

/-- The sphere with two basepoints has analytic data. -/
theorem spherePair_data : SpherePair.diagram.k = 2 ∧ Nonempty (AnalyticData SpherePair.diagram) :=
  ⟨rfl, ⟨SpherePair.data⟩⟩

/-- Every data: the marked points are finitely many points off the circles, `V` is open, misses
the tori and contains the diagonal and the divisors of the marked points, and the metric is
compatible with `j`, so that `η(v, w) = g(i v, w)` is a Kähler form. -/
theorem data_properties {D : PointedDiagram} (A : NearlySymmetricData D) :
    A.marked.Finite ∧ Disjoint A.marked (⋃ k, range (D.lower k) ∪ range (D.upper k)) ∧
      IsOpen A.nearDiagonal ∧
      Disjoint A.nearDiagonal (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) ∧
      (∀ (p : D.Surface) (v w : ℂ),
        A.metric.inner p (Complex.I * v) (Complex.I * w) = A.metric.inner p v w) ∧
      (∀ p, ¬ Function.Injective p → SymmetricProductSpace.mk p ∈ A.nearDiagonal) ∧
      ∀ p : Fin D.d → D.Surface, ∀ k, p k ∈ A.marked →
        SymmetricProductSpace.mk p ∈ A.nearDiagonal := by
  obtain ⟨hf, ho, hV, hdiag, hdiv, hT, hg⟩ := A.isData
  exact ⟨hf, ho, hV, hT, hg, fun p hp => hdiag ⟨p, hp, rfl⟩, fun p k hk => hdiv ⟨p, ⟨k, hk⟩, rfl⟩⟩

/-- The open set of analytic data contains the divisor of every basepoint. -/
theorem basepoint_divisor_mem {D : PointedDiagram} (A : AnalyticData D) (m : Fin D.k)
    {p : Fin D.d → D.Surface} {i : Fin D.d} (h : p i = D.w m) :
    SymmetricProductSpace.mk p ∈ A.nearDiagonal :=
  (data_properties A.toNearlySymmetricData).2.2.2.2.2.2 p i (h ▸ A.w_mem m)

/-! ### Paths and genericity -/

/-- A path is a member of the space of nearly symmetric paths. -/
theorem isPath_iff {D : PointedDiagram} (A : NearlySymmetricData D)
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    A.IsPath J ↔ J ∈ nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
      {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
        A.metric F} :=
  ⟨fun h => ⟨h, fun _ hs => NearlySymmetricTripleSanity.model_apply_of_path
      A.isData h hs⟩, fun h => h.1⟩

/-- The complex structure is a path. -/
theorem isPath_complexStructure {D : PointedDiagram} (A : NearlySymmetricData D) :
    A.IsPath (complexStructurePath (SymmetricProductSpace D.Surface D.d)) :=
  GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath A.exists_isNearlySymmetric

/-- Every structure of a path squares to minus one. -/
theorem isPath_sq {D : PointedDiagram} (A : NearlySymmetricData D)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : SymmetricProductSpace D.Surface D.d)
    (v : Fin D.d → ℂ) : J s x (J s x v) = -v :=
  hJ.1.1 s hs x v

/-- Both tori are totally real for every structure of a path: it sends no non-zero tangent vector
of a torus to a tangent vector of that torus. -/
theorem isPath_totallyReal {D : PointedDiagram} (A : NearlySymmetricData D)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {c : Fin D.d → Circle → D.Surface}
    (hc : c = D.lower ∨ c = D.upper) (θ : Fin D.d → Circle)
    {v w : Fin D.d → EuclideanSpace ℝ (Fin 1)}
    (h : J s (SymmetricProductSpace.mk fun k => c k (θ k))
        (mfderiv (ModelWithCorners.pi fun _ : Fin D.d => 𝓡 1) 𝓘(ℝ, Fin D.d → ℂ)
          (fun θ : Fin D.d → Circle => SymmetricProductSpace.mk fun k => c k (θ k)) θ v) =
      mfderiv (ModelWithCorners.pi fun _ : Fin D.d => 𝓡 1) 𝓘(ℝ, Fin D.d → ℂ)
        (fun θ : Fin D.d → Circle => SymmetricProductSpace.mk fun k => c k (θ k)) θ w) :
    v = 0 := by
  obtain ⟨-, -, -, -, -, hT, hg⟩ := A.isData
  have hce : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k) := by
    rcases hc with rfl | rfl
    exacts [D.lower_isSmoothEmbedding, D.upper_isSmoothEmbedding]
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := SmoothEmbedding.isManifold_real _
  set p : Fin D.d → D.Surface := fun k => c k (θ k)
  have hpV : SymmetricProductSpace.mk p ∉ A.nearDiagonal := fun hm => disjoint_left.1 hT hm (by
    rcases hc with rfl | rfl
    exacts [Or.inl ⟨p, fun k => ⟨θ k, rfl⟩, rfl⟩, Or.inr ⟨p, fun k => ⟨θ k, rfl⟩, rfl⟩])
  let B : Fin D.d → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ := fun k => mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (c k) (θ k)
  have hder : ∀ u : Fin D.d → EuclideanSpace ℝ (Fin 1),
      mfderiv (ModelWithCorners.pi fun _ : Fin D.d => 𝓡 1) 𝓘(ℝ, Fin D.d → ℂ)
        (fun θ : Fin D.d → Circle => SymmetricProductSpace.mk fun k => c k (θ k)) θ u =
      mfderiv (ModelWithCorners.pi fun _ : Fin D.d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin D.d → ℂ)
        SymmetricProductSpace.mk p fun k => B k (u k) := fun u =>
    congrArg (fun L : (Fin D.d → EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin D.d → ℂ) => L u)
      ((SymmetricProductSpace.contMDiff_mk_real.mdifferentiable (by simp) p).hasMFDerivAt.comp θ
        (SymmetricProductSpace.hasMFDerivAt_pi_circles fun k =>
          ((hce k).contMDiff.mdifferentiable (by simp) (θ k)).hasMFDerivAt)).mfderiv
  by_contra hv
  have hv' : (fun k => B k (v k)) ≠ 0 := fun h0 => hv (funext fun k =>
    (hce k).isImmersion.injective_mfderiv (by simp) (θ k)
      ((congrFun h0 k).trans (map_zero (B k)).symm))
  rw [hder, hder] at h
  refine (hJ.2.2 s hs p hpV _ _ hv' h.symm).ne' (Finset.sum_eq_zero fun k _ => ?_)
  have hspan : ∀ u, B k u = (u 0 : ℂ) * B k (EuclideanSpace.single 0 1) := fun u => by
    rw [← Complex.real_smul, ← map_smul]
    congr 1
    ext i
    simp [Subsingleton.elim i 0]
  refine (TorusShear.inner_I_mul_eq (L := A.metric.inner (p k)) (A.metric.symm (p k)) (hg (p k))
    (B k (v k)) (B k (w k))).trans (mul_eq_zero_of_right _ ?_)
  rw [hspan (v k), hspan (w k), map_mul, Complex.conj_ofReal, mul_mul_mul_comm,
    ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_im]

/-- Taming is open: near a path every family of almost complex structures that is the complex
structure on `V` is a path, in particular near the complex structure itself. -/
theorem isPath_eventually {D : PointedDiagram} (A : NearlySymmetricData D)
    {J₀ : PathSpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J₀) :
    Filter.Eventually
      (fun J : PathSpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) => A.IsPath J)
      (nhdsWithin (X := PathSpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) J₀
        {J | IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) J ∧ ∀ s ∈ Icc (0 : ℝ) 1,
          ∀ x ∈ A.nearDiagonal, ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v}) :=
  (eventually_isNearlySymmetricPathFor A.isOpen_nearDiagonal A.diagonal_subset hJ).filter_mono
    (nhdsWithin_mono _ fun _ h => mem_smoothPaths_iff.2 h)

/-- A path of analytic data is the complex structure at the divisor of a basepoint. -/
theorem isPath_eq_I_at_basepoint {D : PointedDiagram} (A : AnalyticData D)
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) (m : Fin D.k) {p : Fin D.d → D.Surface} {i : Fin D.d} (h : p i = D.w m)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (v : Fin D.d → ℂ) :
    J s (SymmetricProductSpace.mk p) v = Complex.I • v :=
  hJ.2.1 s hs _ (basepoint_divisor_mem A m h) v

/-- Non-example. The opposite of the complex structure is no path of analytic data. -/
theorem not_isPath_neg {D : PointedDiagram} (A : AnalyticData D) (m : Fin D.k) :
    ¬ A.IsPath (fun _ x => -(complexStructure (SymmetricProductSpace D.Surface D.d) x)) := by
  intro h
  have h1 : -(Complex.I • (fun _ : Fin D.d => (1 : ℂ))) = Complex.I • fun _ : Fin D.d => (1 : ℂ) :=
    isPath_eq_I_at_basepoint A h m (p := fun _ => D.w m) (i := ⟨0, D.d_pos⟩) rfl
      (left_mem_Icc.2 zero_le_one) (fun _ : Fin D.d => (1 : ℂ))
  have h2 := congrArg Complex.im (congrFun h1 ⟨0, D.d_pos⟩)
  simp at h2
  linarith

/-- Example. A sheared path is a path of the diagram of `S³` other than the complex structure. -/
theorem isPath_sheared :
    threeSphereData.IsPath
      (TorusShear.shearedPath (fun s => s)
        (complexStructurePath (SymmetricProductSpace AngleTorus 1))) ∧
      ¬ ∀ v : Fin 1 → ℂ, TorusShear.shearedPath (fun s => s)
        (complexStructurePath (SymmetricProductSpace AngleTorus 1)) (1 / 2) TorusShear.crossing v =
          Complex.I • v :=
  ⟨TorusShear.isNearlySymmetricPathFor_shearedPath contDiff_id
      (fun _ hx v => TorusShear.shearGenerator_eq_zero hx v) AngleTorus.flatMetric_mul_I
      (isPath_complexStructure threeSphereData.toNearlySymmetricData),
    TorusShear.shearedPath_ne (by norm_num) fun _ => rfl⟩

/-- Non-example. The structures of the paths are not convex: the mean of the complex structure and
of a sheared one is the complex structure on `V` and tames the Kähler form, but is no path. -/
theorem not_isPath_mean :
    threeSphereData.IsPath (TorusShear.shearedPath (fun _ => 1)
        (complexStructurePath (SymmetricProductSpace AngleTorus 1))) ∧
      ¬ threeSphereData.IsPath fun s x => (1 / 2 : ℝ) •
        (complexStructurePath (SymmetricProductSpace AngleTorus 1) s x +
          TorusShear.shearedPath (fun _ => 1)
            (complexStructurePath (SymmetricProductSpace AngleTorus 1)) s x) :=
  ⟨TorusShear.isNearlySymmetricPathFor_shearedPath contDiff_const
      (fun _ hx v => TorusShear.shearGenerator_eq_zero hx v) AngleTorus.flatMetric_mul_I
      (isPath_complexStructure threeSphereData.toNearlySymmetricData),
    TorusShear.not_isNearlySymmetricPathFor_meanPath⟩

/-- What every path has holds for a generic one, and what none has does not. -/
theorem holdsForGenericPath_trivial {D : PointedDiagram} (A : NearlySymmetricData D) :
    A.HoldsForGenericPath A.IsPath ∧ ¬ A.HoldsForGenericPath fun _ => False :=
  ⟨GenericPathSanity.holdsForGenericPath_of_forall fun _ h => h,
    GenericPathSanity.not_holdsForGenericPath_false_mk⟩

/-- Generic properties pass to weaker ones. -/
theorem holdsForGenericPath_mono {D : PointedDiagram} (A : NearlySymmetricData D)
    {P Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (h : ∀ J, A.IsPath J → P J → Q J) (hP : A.HoldsForGenericPath P) :
    A.HoldsForGenericPath Q :=
  GenericPathSanity.holdsForGenericPath_mono h hP

/-- Two generic properties hold together for a generic path, so generic means neither on some
non-empty open set of paths nor only on a dense set. -/
theorem holdsForGenericPath_and {D : PointedDiagram} (A : NearlySymmetricData D)
    (P Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop)
    (hP : A.HoldsForGenericPath P) (hQ : A.HoldsForGenericPath Q) :
    A.HoldsForGenericPath fun J => P J ∧ Q J :=
  holdsForGenericPath_mono A (fun J _ h => ⟨h true, h false⟩)
    (A.holdsForGenericPath_forall (ι := Bool) (P := fun b => bif b then P else Q)
      fun b => by cases b <;> assumption)

/-- Countably many generic properties hold at once for a generic path. -/
theorem holdsForGenericPath_countable {D : PointedDiagram} (A : NearlySymmetricData D)
    (P : ℕ → (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop)
    (h : ∀ n, A.HoldsForGenericPath (P n)) : A.HoldsForGenericPath fun J => ∀ n, P n J :=
  A.holdsForGenericPath_forall h

/-- Generic does not mean every path: a generic path differs from the complex structure at the
crossing, although the complex structure is a path. -/
theorem holdsForGenericPath_crossing_ne :
    threeSphereData.HoldsForGenericPath (fun J => ¬ ∀ v : Fin 1 → ℂ,
        J (1 / 2) TorusShear.crossing v = Complex.I • v) ∧
      threeSphereData.IsPath (complexStructurePath (SymmetricProductSpace AngleTorus 1)) :=
  ⟨GenericPathSanity.holdsForGenericPath_iff_model_univ.2
      ((GenericPathSanity.holdsForGenericPath_torus_crossing_ne
        ⟨_, GenericPathSanity.isNearlySymmetric_torus.1⟩ ⊤).1),
    isPath_complexStructure threeSphereData.toNearlySymmetricData⟩

/-- Generic does not mean some path: being the complex structure at the crossing does not hold for a
generic path. -/
theorem not_holdsForGenericPath_crossing_eq :
    ¬ threeSphereData.HoldsForGenericPath (fun J => ∀ v : Fin 1 → ℂ,
        J (1 / 2) TorusShear.crossing v = Complex.I • v) := fun h =>
  GenericPathSanity.not_holdsForGenericPath_torus_crossing_eq
    ⟨_, GenericPathSanity.isNearlySymmetric_torus.1⟩
    (GenericPathSanity.holdsForGenericPath_iff_model_univ.2
      (GenericPathSanity.holdsForGenericPath_iff_model_univ.1 h))

/-! ### The diagrams of the sources -/

/-- A pointed Heegaard diagram of a manifold with a complex structure on its surface and at least
one circle of each kind, pulled back to that surface, is a pointed diagram of the same genus and
number of basepoints, with `g + k - 1` circles in each family; it is admissible exactly when the
diagram in the manifold is. -/
theorem exists_diagram_of_isComplexHeegaardDiagram {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → M}
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) (hd : 0 < g + k - 1) :
    ∃ D : PointedDiagram, D.genus = g ∧ D.k = k ∧ D.d = g + k - 1 ∧ Nonempty (D.Surface ≃ S) ∧
      (D.IsAdmissible ↔ Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w)) := by
  obtain ⟨a, b, w', hab, hw⟩ := PointedDiagram.exists_lifts_of_isComplex h
  exact ⟨PointedDiagram.ofComplex h hd hab hw, rfl, rfl, rfl, ⟨Equiv.refl _⟩,
    PointedDiagram.isAdmissible_ofComplex_iff h hd hab hw⟩

end FloerAnalysis.DiagramSanity
