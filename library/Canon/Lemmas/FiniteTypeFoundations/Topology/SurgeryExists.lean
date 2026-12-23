/-
A cobordism can be reglued along any framed solid tori in its interior.
-/
import Canon.FiniteTypeFoundations.FiniteType.YSurgery
import Canon.Lemmas.Clasper.ClasperSum
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.FiniteTypeFoundations.Topology.BoundaryOrientation
import Canon.Lemmas.FiniteTypeFoundations.Topology.ModelPieces
import Canon.Lemmas.FiniteTypeFoundations.Topology.OpenGluing
import Canon.Lemmas.FiniteTypeFoundations.Topology.OpenSolidTori

/-!
# Surgery rel boundary exists

The complement of the cores of finitely many framed solid tori in a cobordism, glued to new open
solid tori with the two angles exchanged, is a cobordism with the same boundary, and is a result
of the surgery.  So surgery along graph claspers in a cobordism always has a result.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_isSurgeryRelBoundary`: surgery along solid tori.
* `FiniteTypeFoundations.Cobordism.exists_isSurgeryAlong`: along the solid tori of an interior
  piece.
-/

open Set Metric Topology TopManifold Clasper
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

open LocalDegree

/-- The abstract new open solid tori: for each index the circle times the open disc. -/
abbrev NewTori (ι : Type) : Type :=
  ι × Circle × ball (0 : ℂ) 1

/-- The argument is a right inverse of the exponential of the circle, read in the plane. -/
theorem exp_arg_eq (ζ : Circle) :
    Complex.exp ((((ζ : ℂ).arg : ℝ) : ℂ) * Complex.I) = ζ := by
  rw [← Circle.coe_exp, Circle.exp_arg]

/-- A space built from a discrete set, the circle and the open disc is made of charts. -/
theorem exists_chart_newTori {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    (p : NewTori ι) :
    ∃ e : OpenPartialHomeomorph (NewTori ι) (EuclideanSpace ℝ (Fin 3)),
      p ∈ e.source := by
  obtain ⟨x, ζ, v⟩ := p
  obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
  obtain ⟨e, he, hee⟩ := isLocalHomeomorph_circleExp t
  have : Nonempty (ball (0 : ℂ) 1) := ⟨v⟩
  have : Nonempty (Circle × ball (0 : ℂ) 1) := ⟨(1, v)⟩
  let e' : OpenPartialHomeomorph (Circle × ball (0 : ℂ) 1) (EuclideanSpace ℝ (Fin 3)) :=
    (e.symm.prod (isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)).transHomeomorph
      (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ × ℂ) (F := EuclideanSpace ℝ (Fin 3))
        (by rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
          finrank_euclideanSpace_fin])).toHomeomorph
  have hx : IsOpenEmbedding (Prod.mk x : Circle × ball (0 : ℂ) 1 → NewTori ι) :=
    .of_continuous_injective_isOpenMap (by fun_prop) (fun a b h => (Prod.mk_inj.1 h).2)
      fun S hS => by
        rw [show Prod.mk x '' S = {x} ×ˢ S from singleton_prod.symm]
        exact (isOpen_discrete _).prod hS
  refine ⟨(hx.toOpenPartialHomeomorph _).symm.trans e', ⟨?_, ?_⟩⟩
  · show (x, Circle.exp t, v) ∈ (hx.toOpenPartialHomeomorph _).target
    rw [hx.toOpenPartialHomeomorph_target]
    exact mem_range_self _
  show (hx.toOpenPartialHomeomorph _).symm (x, Circle.exp t, v) ∈ e'.source
  rw [hx.toOpenPartialHomeomorph_left_inv]
  exact ⟨congrFun hee t ▸ e.map_source he, trivial⟩

/-- The map of the abstract open solid tori which framed solid tori give. -/
theorem exists_coreEmbedding {ι M : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace M] (hM : IsTopologicalManifold 3 M) {κ : ι → ℝ × ℂ → M}
    (hc : ∀ x, ContinuousOn (κ x) ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1))
    (hinj : ∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q = κ x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)) :
    ∃ k : NewTori ι → M, IsOpenEmbedding k ∧
      (∀ p, k p ∈ manifoldInterior 3 M) ∧
      ∀ x (t : ℝ) (v : ball (0 : ℂ) 1), k (x, Circle.exp t, v) = κ x (t, v) := by
  let k : NewTori ι → M := fun p => κ p.1 ((p.2.1 : ℂ).arg, p.2.2)
  have hk : ∀ x (t : ℝ) (v : ball (0 : ℂ) 1), k (x, Circle.exp t, v) = κ x (t, v) := fun x t v =>
    (hinj x x _ ⟨trivial, v.2⟩ _ ⟨trivial, v.2⟩).2
      ⟨rfl, rfl, (exp_arg_eq _).trans (Circle.coe_exp t)⟩
  have hQ : IsOpenQuotientMap (Prod.map Circle.exp (id : ball (0 : ℂ) 1 → ball (0 : ℂ) 1)) :=
    IsOpenQuotientMap.prodMap
      ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩
      IsOpenQuotientMap.id
  have hkc : Continuous k := continuous_prod_of_discrete_left.2 fun x => by
    rw [hQ.isQuotientMap.continuous_iff]
    refine ((hc x).comp_continuous (f := fun q : ℝ × ball (0 : ℂ) 1 => (q.1, (q.2 : ℂ)))
      (by fun_prop) fun q => ⟨trivial, q.2.2⟩).congr fun q => ?_
    exact (hk x q.1 q.2).symm
  have hki : Function.Injective k := fun ⟨x, ζ, v⟩ ⟨x', ζ', v'⟩ e => by
    obtain ⟨rfl, h2, h3⟩ := (hinj x x' _ ⟨trivial, v.2⟩ _ ⟨trivial, v'.2⟩).1 e
    obtain rfl : v = v' := Subtype.ext h2
    rw [exp_arg_eq, exp_arg_eq] at h3
    obtain rfl : ζ = ζ' := Circle.ext h3
    rfl
  obtain ⟨h1, h2⟩ := isOpenEmbedding_interior_of_injective hM exists_chart_newTori hkc hki
  exact ⟨k, h1, fun p => h2 p, hk⟩

/-- A punctured new solid torus is connected. -/
theorem isPreconnected_puncturedTorus {ι : Type} [TopologicalSpace ι] (x : ι) :
    IsPreconnected {y : NewTori ι | y.1 = x ∧ (y.2.2 : ℂ) ≠ 0} := by
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  let j : Circle × Circle × Ioo (0 : ℝ) 1 → NewTori ι := fun p =>
    (x, p.1, ⟨(p.2.2 : ℂ) * p.2.1, by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg p.2.2.2.1.le]
      exact p.2.2.2.2⟩)
  have hjr : range j = {y : NewTori ι | y.1 = x ∧ (y.2.2 : ℂ) ≠ 0} := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨rfl, mul_ne_zero (by exact_mod_cast p.2.2.2.1.ne') (Circle.coe_ne_zero _)⟩
    · rintro ⟨rfl, hy⟩
      refine ⟨(y.2.1, Circle.exp (y.2.2 : ℂ).arg, ⟨‖(y.2.2 : ℂ)‖, norm_pos_iff.2 hy,
        mem_ball_zero_iff.1 y.2.2.2⟩), Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))⟩
      simp [j, Circle.coe_exp]
  rw [← hjr]
  exact isPreconnected_range (by fun_prop)

/-- Removing the cores of embedded open solid tori from a connected open set which contains
them leaves it connected. -/
theorem isPreconnected_inter_compl_cores {ι M : Type} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace M] {k : NewTori ι → M} (hk : IsOpenEmbedding k) {C : Set M} (hC : IsOpen C)
    (hkC : ∀ p, k p ∈ C ↔ (p.2.2 : ℂ) ≠ 0) (hcov : ∀ y ∉ C, y ∈ range k) {S : Set M}
    (hS : IsPreconnected S) (hkS : ∀ p, k p ∈ S) :
    IsPreconnected (S ∩ C) := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  have h : IsPreconnected (Subtype.val ⁻¹' C : Set S) := by
    refine Clasper.isPreconnected_of_cover
      (V := fun x => Subtype.val ⁻¹' (k '' {y | y.1 = x})) (hC.preimage continuous_subtype_val)
      (fun x => (hk.isOpenMap _ ((isOpen_discrete ({x} : Set ι)).preimage continuous_fst)).preimage
        continuous_subtype_val) (eq_univ_of_forall fun y => ?_)
      (fun x x' hne => disjoint_left.2 ?_) fun x => ?_
    · by_cases hy : (y : M) ∈ C
      · exact Or.inl hy
      · obtain ⟨p, hp⟩ := hcov _ hy
        exact Or.inr (mem_iUnion.2 ⟨p.1, p, rfl, hp⟩)
    · rintro _ ⟨p, hp, e⟩ ⟨q, hq, e'⟩
      have hpq := congrArg Prod.fst (hk.injective (e.trans e'.symm))
      exact hne ((hp : p.1 = x).symm.trans (hpq.trans hq))
    · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [show Subtype.val '' (Subtype.val ⁻¹' (k '' {y | y.1 = x}) ∩ Subtype.val ⁻¹' C : Set S) =
        k '' {y : NewTori ι | y.1 = x ∧ (y.2.2 : ℂ) ≠ 0} from ?_]
      · exact (isPreconnected_puncturedTorus x).image k hk.continuous.continuousOn
      ext z
      constructor
      · rintro ⟨w, ⟨⟨y, hy, e⟩, hz⟩, rfl⟩
        exact ⟨y, ⟨hy, (hkC y).1 (e ▸ hz)⟩, e⟩
      · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
        exact ⟨⟨k y, hkS y⟩, ⟨⟨y, hy, rfl⟩, (hkC y).2 hy'⟩, rfl⟩
  rw [← Subtype.image_preimage_coe]
  exact h.image _ continuous_subtype_val.continuousOn

/-- **A cobordism can be reglued** along finitely many disjoint open solid tori in it. -/
theorem Cobordism.exists_isSurgeryRelBoundary {g f : ℕ} (M : Cobordism g f) {ι : Type} [Finite ι]
    (κ : ι → ℝ × ℂ → M.carrier)
    (hc : ∀ x, ContinuousOn (κ x) ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1))
    (hinj : ∀ x x', ∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1,
      ∀ q' ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1, κ x q = κ x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)) :
    ∃ N : Cobordism g f, IsSurgeryRelBoundary κ M.param N.param := by
  classical
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have := M.compactSpace
  have := M.connectedSpace
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := hM.1
  have := regularSpace_of_manifold hM
  obtain ⟨k, hk, hkI, hkκ⟩ := exists_coreEmbedding hM hc hinj
  let C : Set M.carrier := (GraphClasper.tubeCores κ)ᶜ
  let V : Set (NewTori ι) := {p | (p.2.2 : ℂ) ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun (by fun_prop) continuous_const
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hcoreMem : ∀ {y : M.carrier}, y ∈ GraphClasper.tubeCores κ ↔
      ∃ x ζ, k (x, ζ, ⟨0, h0⟩) = y := by
    intro y
    simp only [GraphClasper.tubeCores, mem_iUnion, mem_range]
    constructor
    · rintro ⟨x, t, rfl⟩; exact ⟨x, Circle.exp t, hkκ x t _⟩
    · rintro ⟨x, ζ, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
      exact ⟨x, t, (hkκ x t ⟨0, h0⟩).symm⟩
  have hkC : ∀ p : NewTori ι, k p ∈ C ↔ (p.2.2 : ℂ) ≠ 0 := by
    intro p
    refine ⟨fun h e => h (hcoreMem.2 ⟨p.1, p.2.1, congrArg k ?_⟩), fun h hm => ?_⟩
    · exact Prod.ext rfl (Prod.ext rfl (Subtype.ext e.symm))
    · obtain ⟨x, ζ, e⟩ := hcoreMem.1 hm
      rw [← hk.injective e] at h
      exact h rfl
  have hcores : GraphClasper.tubeCores κ = k '' {p | (p.2.2 : ℂ) = 0} := by
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨x, ζ, rfl⟩ := hcoreMem.1 hy
      exact ⟨(x, ζ, ⟨0, h0⟩), rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact not_not.1 fun h => (hkC p).1 h hp
  -- the closed half tori
  let half : Set (NewTori ι) := {p | ‖(p.2.2 : ℂ)‖ ≤ 1 / 2}
  have hhalf : IsCompact half := by
    rw [(hk.isEmbedding.isCompact_iff)]
    have : CompactSpace (closedBall (0 : ℂ) (1 / 2)) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hsub : ∀ w : closedBall (0 : ℂ) (1 / 2), (w : ℂ) ∈ ball (0 : ℂ) 1 := fun w =>
      mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 w.2])
    have hr : k '' half = range fun p : ι × Circle × closedBall (0 : ℂ) (1 / 2) =>
        k (p.1, p.2.1, ⟨p.2.2, hsub p.2.2⟩) := by
      ext y
      constructor
      · rintro ⟨⟨x, ζ, v⟩, hp, rfl⟩
        exact ⟨(x, ζ, ⟨v, mem_closedBall_zero_iff.2 hp⟩), rfl⟩
      · rintro ⟨⟨x, ζ, v⟩, rfl⟩
        exact ⟨_, mem_closedBall_zero_iff.1 v.2, rfl⟩
    rw [hr]
    exact isCompact_range (hk.continuous.comp (by fun_prop))
  have hC : IsOpen C := by
    refine isOpen_compl_iff.2 ?_
    rw [hcores]
    exact ((hhalf.of_isClosed_subset (isClosed_eq (by fun_prop) continuous_const)
      fun p (hp : (p.2.2 : ℂ) = 0) => by simp [half, hp]).image hk.continuous).isClosed
  -- the gluing map
  have hne' : ∀ p : V, (‖(p.1.2.2 : ℂ)‖ : ℂ) ≠ 0 := fun p =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 p.2)
  have hu : ∀ p : V, (Circle.exp ((p.1.2.2 : ℂ)).arg : ℂ) =
      (p.1.2.2 : ℂ) / (‖(p.1.2.2 : ℂ)‖ : ℂ) := fun p => by
    rw [eq_div_iff (hne' p), Circle.coe_exp, mul_comm,
      Complex.norm_mul_exp_arg_mul_I]
  have hin : ∀ (v : ball (0 : ℂ) 1) (ζ : Circle), (‖(v : ℂ)‖ : ℂ) * ζ ∈ ball (0 : ℂ) 1 :=
    fun v ζ => by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
      exact mem_ball_zero_iff.1 v.2
  let S : V → NewTori ι := fun p =>
    (p.1.1, Circle.exp ((p.1.2.2 : ℂ)).arg, ⟨_, hin p.1.2.2 p.1.2.1⁻¹⟩)
  have hSc : Continuous S := by
    refine (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.prodMk ?_ ?_)
    · refine continuous_induced_rng.2 ?_
      refine Continuous.congr ?_ fun p => (hu p).symm
      exact (by fun_prop : Continuous fun p : V => (p.1.2.2 : ℂ)).div (by fun_prop)
        hne'
    · exact Continuous.subtype_mk (by fun_prop) _
  have hSne : ∀ p : V, ((S p).2.2 : ℂ) ≠ 0 := fun p =>
    mul_ne_zero (hne' p) (Circle.coe_ne_zero _)
  have hSi : Function.Injective S := by
    rintro ⟨⟨x, ζ, v⟩, hp⟩ ⟨⟨x', ζ', v'⟩, hp'⟩ e
    simp only [S, Prod.mk.injEq, Subtype.mk.injEq] at e
    obtain ⟨rfl, e1, e2⟩ := e
    have hn : ‖(v : ℂ)‖ = ‖(v' : ℂ)‖ := by simpa [Circle.norm_coe] using congrArg norm e2
    rw [hn] at e2
    obtain rfl : ζ = ζ' :=
      inv_injective (Circle.ext (mul_left_cancel₀ (hne' ⟨_, hp'⟩) e2))
    have e3 := congrArg (fun z : Circle => (z : ℂ)) e1
    rw [hu ⟨_, hp⟩, hu ⟨_, hp'⟩] at e3
    simp only [hn] at e3
    obtain rfl : v = v' := Subtype.ext ((div_left_inj' (hne' ⟨_, hp'⟩)).1 e3)
    rfl
  have hS : ∀ p : NewTori ι, (p.2.2 : ℂ) ≠ 0 → ∃ q : V, S q = p := by
    rintro ⟨x, η, w⟩ hw
    refine ⟨⟨(x, (Circle.exp (w : ℂ).arg)⁻¹, ⟨_, hin w η⟩),
      mul_ne_zero (by simpa using hw) (Circle.coe_ne_zero _)⟩, Prod.ext rfl (Prod.ext ?_ ?_)⟩
    · refine Circle.ext ?_
      rw [hu]
      have : (‖(w : ℂ)‖ : ℂ) ≠ 0 := by simpa using hw
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
      field_simp
    · refine Subtype.ext ?_
      simp only [S, inv_inv, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  let G : V → C := fun p => ⟨k (S p), (hkC _).2 (hSne p)⟩
  have hG : IsOpenEmbedding G := by
    refine IsOpenEmbedding.of_comp _ hC.isOpenEmbedding_subtypeVal ?_
    refine (isOpenEmbedding_interior_of_injective hM (fun p : V => ?_) (hk.continuous.comp hSc)
      (hk.injective.comp hSi)).1
    obtain ⟨e, he⟩ := exists_chart_newTori p.1
    have : Nonempty V := ⟨p⟩
    exact ⟨(hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e, trivial, he⟩
  obtain ⟨X, _, a, b, ha, hb, hab, hglue⟩ := exists_openGluing hV hG
  -- the boundary stays
  have hparam : ∀ p, M.param p ∈ C := fun p hm => by
    rw [hcores] at hm
    obtain ⟨q, -, e⟩ := hm
    exact hkI q (M.range_param.subset ⟨p, e.symm⟩)
  have : Nonempty (modelSurface g f) := ⟨modelTop g f (surfaceBasepoint g)⟩
  let d : X := a ⟨_, hparam (Classical.arbitrary _)⟩
  let φ : M.carrier → X := fun y => if h : y ∈ C then a ⟨y, h⟩ else d
  have hφ : ∀ (y) (h : y ∈ C), φ y = a ⟨y, h⟩ := fun y h => dif_pos h
  have hφC : C.domRestrict φ = a := funext fun p => hφ _ p.2
  have hφe : IsOpenEmbedding (C.domRestrict φ) := hφC ▸ ha
  -- the topology
  have : SecondCountableTopology X := by
    have : SecondCountableTopology (NewTori ι) := inferInstance
    have : SecondCountableTopology C := inferInstance
    have := ha.isEmbedding.toHomeomorph.symm.secondCountableTopology
    have := hb.isEmbedding.toHomeomorph.symm.secondCountableTopology
    have : ∀ i : Bool, SecondCountableTopology ↥(cond i (range a) (range b)) := by
      rintro (_ | _) <;> assumption
    exact TopologicalSpace.secondCountableTopology_of_countable_cover
      (U := fun i => cond i (range a) (range b))
      (by rintro (_ | _); exacts [hb.isOpen_range, ha.isOpen_range])
      (by rw [← union_eq_iUnion]; exact hab)
  have sepA : ∀ {u : X}, u ∉ range b → ∀ w : NewTori ι, (w.2.2 : ℂ) = 0 →
      ∃ U W, IsOpen U ∧ IsOpen W ∧ u ∈ U ∧ b w ∈ W ∧ Disjoint U W := by
    intro u hu w hw
    obtain ⟨p, rfl⟩ : u ∈ range a := (hab.symm.subset (mem_univ u)).resolve_right hu
    let K : Set C := Subtype.val ⁻¹' (k '' half)
    have hK : IsClosed K := (hhalf.image hk.continuous).isClosed.preimage continuous_subtype_val
    refine ⟨a '' Kᶜ, b '' {y | ‖(y.2.2 : ℂ)‖ < 1 / 2}, ha.isOpenMap _ hK.isOpen_compl,
      hb.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const), ⟨p, fun hpK => ?_, rfl⟩,
      ⟨w, by simp [hw], rfl⟩, disjoint_left.2 ?_⟩
    · obtain ⟨q, -, hq⟩ := hpK
      obtain ⟨r, rfl⟩ := hS q ((hkC q).1 (hq ▸ p.2))
      exact hu ⟨r, ((hglue p r).2 ⟨r.2, Subtype.ext hq⟩).symm⟩
    · rintro _ ⟨p', hp', rfl⟩ ⟨y, hy, e⟩
      obtain ⟨h, rfl⟩ := (hglue p' y).1 e.symm
      refine hp' ⟨S ⟨y, h⟩, ?_, rfl⟩
      show ‖((S ⟨y, h⟩).2.2 : ℂ)‖ ≤ 1 / 2
      simpa [S, Circle.norm_coe] using (show ‖(y.2.2 : ℂ)‖ < 1 / 2 from hy).le
  have : T2Space X := by
    refine ⟨fun u v huv => ?_⟩
    have inside : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] {j : Y → X}, IsOpenEmbedding j →
        u ∈ range j → v ∈ range j →
        ∃ U W, IsOpen U ∧ IsOpen W ∧ u ∈ U ∧ v ∈ W ∧ Disjoint U W := by
      rintro Y _ _ j hj ⟨p, rfl⟩ ⟨q, rfl⟩
      obtain ⟨U, W, hU, hW, hp, hq, hd⟩ := t2_separation fun e : p = q => huv (congrArg j e)
      exact ⟨j '' U, j '' W, hj.isOpenMap U hU, hj.isOpenMap W hW, mem_image_of_mem j hp,
        mem_image_of_mem j hq, hd.image hj.injective.injOn (subset_univ _) (subset_univ _)⟩
    have hcore : ∀ {z : X}, z ∉ range a → ∃ w : NewTori ι, (w.2.2 : ℂ) = 0 ∧ b w = z :=
        fun {z} hz => by
      obtain ⟨w, rfl⟩ : z ∈ range b := (hab.symm.subset (mem_univ z)).resolve_left hz
      refine ⟨w, not_not.1 fun h => hz ⟨G ⟨w, h⟩, (hglue _ w).2 ⟨h, rfl⟩⟩, rfl⟩
    by_cases hua : u ∈ range a <;> by_cases hva : v ∈ range a
    · exact inside ha hua hva
    · obtain ⟨w, hw, rfl⟩ := hcore hva
      by_cases hub : u ∈ range b
      · exact inside hb hub (mem_range_self w)
      · exact sepA hub w hw
    · obtain ⟨w, hw, rfl⟩ := hcore hua
      by_cases hvb : v ∈ range b
      · exact inside hb (mem_range_self w) hvb
      · obtain ⟨U, W, hU, hW, hv, hw', hd⟩ := sepA hvb w hw
        exact ⟨W, U, hW, hU, hw', hv, hd.symm⟩
    · exact inside hb ((hab.symm.subset (mem_univ u)).resolve_left hua)
        ((hab.symm.subset (mem_univ v)).resolve_left hva)
  have hX : IsTopologicalManifold 3 X := by
    refine ⟨inferInstance, inferInstance, fun z => ?_⟩
    rcases hab.symm.subset (mem_univ z) with ⟨p, rfl⟩ | ⟨y, rfl⟩
    · have : Nonempty C := ⟨p⟩
      let e := (ha.toOpenPartialHomeomorph _).symm.trans
        (hC.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)
      have hp : a p ∈ e.source :=
        ⟨show a p ∈ (ha.toOpenPartialHomeomorph _).target by
          rw [ha.toOpenPartialHomeomorph_target]; exact mem_range_self p, trivial⟩
      have hep : e (a p) = p := congrArg Subtype.val (ha.toOpenPartialHomeomorph_left_inv _)
      rcases hM.2.2 p with ⟨Φ, hΦ⟩ | ⟨hn, Φ, hΦ, hΦ0⟩
      · exact Or.inl ⟨e.trans Φ, hp, show e (a p) ∈ Φ.source by rw [hep]; exact hΦ⟩
      · refine Or.inr ⟨hn, e.trans Φ, ⟨hp, show e (a p) ∈ Φ.source by rw [hep]; exact hΦ⟩, ?_⟩
        show (Φ (e (a p))).1 0 = 0
        rw [hep]; exact hΦ0
    · obtain ⟨e, he⟩ := exists_chart_newTori y
      have : Nonempty (NewTori ι) := ⟨y⟩
      exact Or.inl ⟨(hb.toOpenPartialHomeomorph _).symm.trans e,
        show b y ∈ (hb.toOpenPartialHomeomorph _).target by
          rw [hb.toOpenPartialHomeomorph_target]; exact mem_range_self y,
        show (hb.toOpenPartialHomeomorph _).symm (b y) ∈ e.source by
          rwa [hb.toOpenPartialHomeomorph_left_inv]⟩
  have : CompactSpace X := by
    let A₀ : Set M.carrier := (k '' {p | ‖(p.2.2 : ℂ)‖ < 1 / 2})ᶜ
    have hA₀C : A₀ ⊆ C := fun y hy hm => hy (by
      rw [hcores] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      exact ⟨p, by simp [show (p.2.2 : ℂ) = 0 from hp], rfl⟩)
    have : CompactSpace A₀ := isCompact_iff_compactSpace.1
      ((hk.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl.isCompact)
    have : CompactSpace half := isCompact_iff_compactSpace.1 hhalf
    refine ⟨?_⟩
    have hcov : (univ : Set X) = range (a ∘ inclusion hA₀C) ∪ range fun p : half => b p := by
      refine (eq_univ_of_forall fun z => ?_).symm
      rcases hab.symm.subset (mem_univ z) with ⟨p, rfl⟩ | ⟨y, rfl⟩
      · by_cases hp : (p : M.carrier) ∈ A₀
        · exact Or.inl ⟨⟨p, hp⟩, rfl⟩
        · obtain ⟨q, hq, hqp⟩ := not_not.1 hp
          obtain ⟨r, rfl⟩ := hS q ((hkC q).1 (hqp ▸ p.2))
          refine Or.inr ⟨⟨r, ?_⟩, ((hglue p r).2 ⟨r.2, Subtype.ext hqp⟩).symm⟩
          simpa [half, S, Circle.norm_coe] using (show ‖((S r).2.2 : ℂ)‖ < 1 / 2 from hq).le
      · by_cases hy : y ∈ half
        · exact Or.inr ⟨⟨y, hy⟩, rfl⟩
        · have hy0 : y ∈ V := fun e => hy (by simp [half, e])
          refine Or.inl ⟨⟨G ⟨y, hy0⟩, fun ⟨q, hq, hqe⟩ => hy ?_⟩, (hglue _ y).2 ⟨hy0, rfl⟩⟩
          have e := hk.injective hqe
          simpa [half, S, e, Circle.norm_coe] using (show ‖(q.2.2 : ℂ)‖ < 1 / 2 from hq).le
    rw [hcov]
    exact (isCompact_range (ha.continuous.comp (continuous_inclusion hA₀C))).union
      (isCompact_range (hb.continuous.comp continuous_subtype_val))
  -- connectedness
  have hcomp : ∀ x, IsOpen {y : NewTori ι | y.1 = x} := fun x =>
    (isOpen_discrete ({x} : Set ι)).preimage continuous_fst
  have : PreconnectedSpace (ball (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_ball (0 : ℂ) 1).isPreconnected
  have hCpre : IsPreconnected C := by
    have h := isPreconnected_inter_compl_cores hk hC hkC
      (fun y hy => by
        obtain ⟨x, ζ, e⟩ := hcoreMem.1 (not_not.1 hy)
        exact ⟨_, e⟩)
      isPreconnected_univ fun p => mem_univ _
    rwa [univ_inter] at h
  have : ConnectedSpace X := by
    have : PreconnectedSpace X := by
      refine Clasper.preconnectedSpace_of_cover (C := range a)
        (V := fun x => range fun q : Circle × ball (0 : ℂ) 1 => b (x, q))
        (eq_univ_of_forall fun z => ?_) ?_
        (fun x => isPreconnected_range (hb.continuous.comp (by fun_prop))) fun x => ?_
      · rcases hab.symm.subset (mem_univ z) with h | ⟨⟨x, q⟩, rfl⟩
        exacts [Or.inl h, Or.inr (mem_iUnion.2 ⟨x, q, rfl⟩)]
      · have : PreconnectedSpace C := Subtype.preconnectedSpace hCpre
        exact isPreconnected_range ha.continuous
      · have hh : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
        exact ⟨b (x, 1, ⟨_, hh⟩), ⟨_, rfl⟩, G ⟨_, show (1 / 2 : ℂ) ≠ 0 by norm_num⟩,
          (hglue _ _).2 ⟨show (1 / 2 : ℂ) ≠ 0 by norm_num, rfl⟩⟩
    exact { toNonempty := ⟨d⟩ }
  -- boundary and orientation
  have hbI : ∀ y, b y ∈ manifoldInterior 3 X := fun y =>
    (isOpenEmbedding_interior_of_injective hX exists_chart_newTori hb.continuous hb.injective).2 y
  have hφI : ∀ y ∈ C, (φ y ∈ manifoldInterior 3 X ↔ y ∈ manifoldInterior 3 M.carrier) :=
    fun y hy => mem_manifoldInterior_iff_of_embedding hC hφe hy
  let m : C(modelSurface g f, X) := ⟨fun p => a ⟨M.param p, hparam p⟩,
    ha.continuous.comp (M.param.continuous.subtype_mk _)⟩
  have hm : IsEmbedding m := (m.continuous.isClosedEmbedding fun p q e =>
    M.isEmbedding_param.injective (congrArg Subtype.val (ha.injective e))).isEmbedding
  have hrange : range m = manifoldBoundary 3 X := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨p, rfl⟩
      by_contra hb'
      refine (hφI _ (hparam p)).1 ?_ (M.range_param.subset ⟨p, rfl⟩)
      rw [hφ _ (hparam p)]
      exact fun {_} h => hb' h
    · rcases hab.symm.subset (mem_univ z) with ⟨p, rfl⟩ | ⟨y, rfl⟩
      · by_cases hp : (p : M.carrier) ∈ manifoldBoundary 3 M.carrier
        · obtain ⟨q, hq⟩ := M.range_param ▸ hp
          exact ⟨q, congrArg a (Subtype.ext hq)⟩
        · have := (hφI _ p.2).2 (fun {_} h => hp h)
          rw [hφ _ p.2] at this
          exact absurd hz this
      · exact absurd hz (hbI y)
  let U : Set M.carrier := C ∩ manifoldInterior 3 M.carrier
  have hU : IsOpen U := hC.inter (LocalDegree.isOpen_manifoldInterior hM)
  have hφU : IsOpenEmbedding (U.domRestrict φ) := hφe.comp
    (IsOpenEmbedding.of_comp (inclusion (inter_subset_left : U ⊆ C))
      hC.isOpenEmbedding_subtypeVal hU.isOpenEmbedding_subtypeVal)
  have hμ := (isFamilyOn_localClass M.orientation hM).mono hU inter_subset_right
  obtain ⟨μB, hμB⟩ := exists_isFamilyOn_pullback (isFamilyOn_localClass M.orientation hM) hk hkI
  have : RegularSpace (NewTori ι) := hk.isEmbedding.isInducing.regularSpace
  have hbU : b ⁻¹' (φ '' U) = V := by
    ext y
    constructor
    · rintro ⟨u, hu, e⟩
      rw [hφ u hu.1] at e
      exact ((hglue _ y).1 e).1
    · intro hy
      exact ⟨_, ⟨(G ⟨y, hy⟩).2, hkI _⟩, (hφ _ _).trans ((hglue _ y).2 ⟨hy, rfl⟩)⟩
  obtain ⟨o, ho⟩ := exists_preservesBoundaryOrientation hX hm hrange
    (nonempty_orientation_of_openCover hX hμ hμB hφU hb
      (C := fun x : ι => {y : NewTori ι | y.1 = x})
      hcomp (fun y => ⟨y.1, rfl⟩) (fun _ _ y h h' => h.symm.trans h')
      (fun x => by rw [hbU]; exact isPreconnected_puncturedTorus x) (by
        refine Subset.antisymm (fun z hz => ?_) (union_subset ?_ (range_subset_iff.2 hbI))
        · rcases hab.symm.subset (mem_univ z) with ⟨p, rfl⟩ | h
          · refine Or.inl ⟨p, ⟨p.2, (hφI _ p.2).1 ?_⟩, hφ _ p.2⟩
            rw [hφ _ p.2]; exact hz
          · exact Or.inr h
        · rintro _ ⟨y, hy, rfl⟩
          exact (hφI y hy.1).2 hy.2))
  let N : Cobordism g f :=
    { carrier := X
      isTopologicalManifold := hX
      compactSpace := inferInstance
      connectedSpace := inferInstance
      orientation := o
      param := m
      isEmbedding_param := hm
      range_param := hrange
      preservesBoundaryOrientation := ho }
  let ν : ι → ℝ × ℂ → X := fun x q =>
    if h : q.2 ∈ ball (0 : ℂ) 1 then b (x, Circle.exp q.1, ⟨q.2, h⟩) else d
  have hν : ∀ x (s : ℝ) (v : ℂ) (h : v ∈ ball (0 : ℂ) 1),
      ν x (s, v) = b (x, Circle.exp s, ⟨v, h⟩) := fun x s v h => dif_pos h
  refine ⟨N, isOpenSolidTori_of_injective hM.exists_halfSpace_chart hc hinj, hparam, φ, ν,
    ⟨hφe, isOpenSolidTori_of_injective hX.exists_halfSpace_chart (fun x => ?_) ?_, ?_, ?_, ?_⟩,
    fun p => hφ _ (hparam p)⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hb.continuous.comp (show Continuous fun q : (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 =>
      ((x, Circle.exp q.1.1, ⟨q.1.2, q.2.2⟩) : NewTori ι) by fun_prop)).congr fun q =>
        (hν x q.1.1 q.1.2 q.2.2).symm
  · rintro x x' ⟨s, v⟩ ⟨-, hv⟩ ⟨s', v'⟩ ⟨-, hv'⟩
    rw [hν x s v hv, hν x' s' v' hv', hb.injective.eq_iff]
    simp [Circle.ext_iff, Circle.coe_exp, and_comm]
  · rintro x s ⟨y, hy, e⟩
    rw [hφ y hy, hν x s 0 h0] at e
    exact ((hglue _ _).1 e).1 rfl
  · refine eq_univ_of_forall fun z => ?_
    rcases hab.symm.subset (mem_univ z) with ⟨p, rfl⟩ | ⟨⟨x, ζ, v⟩, rfl⟩
    · exact Or.inl ⟨p, p.2, hφ _ p.2⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective ζ
      exact Or.inr (mem_iUnion.2 ⟨x, (s, (v : ℂ)), ⟨trivial, v.2⟩, hν x s v v.2⟩)
  · intro x t θ r hr
    have hn : ∀ c : ℝ, ‖(r : ℂ) * Complex.exp ((c : ℂ) * Complex.I)‖ = r := fun c => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
    have hmem : ∀ c : ℝ, (r : ℂ) * Complex.exp ((c : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 :=
      fun c => by rw [mem_ball_zero_iff, hn]; exact hr.2
    have hne : ∀ c : ℝ, (r : ℂ) * Complex.exp ((c : ℂ) * Complex.I) ≠ 0 := fun c => by
      rw [← norm_pos_iff, hn]; exact hr.1
    let y : V := ⟨(x, Circle.exp (-θ), ⟨_, hmem t⟩), hne t⟩
    have hSy : S y = (x, Circle.exp t, ⟨_, hmem θ⟩) := by
      refine Prod.ext rfl (Prod.ext (Circle.ext ?_) (Subtype.ext ?_))
      · show (Circle.exp (((y.1.2.2 : ℂ)).arg) : ℂ) = _
        rw [hu y]
        simp only [y, hn, Circle.coe_exp]
        rw [mul_div_cancel_left₀ _ (by exact_mod_cast hr.1.ne')]
      · show (‖((y.1.2.2 : ℂ))‖ : ℂ) * ((Circle.exp (-θ))⁻¹ : Circle) = _
        simp only [y, hn, ← Circle.exp_neg, neg_neg, Circle.coe_exp]
    have hmemC : κ x (t, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∈ C := by
      rw [← hkκ x t ⟨_, hmem θ⟩]; exact (hkC _).2 (hne θ)
    rw [hν x (-θ) _ (hmem t), hφ _ hmemC]
    refine (hglue _ _).2 ⟨hne t, Subtype.ext ?_⟩
    show k (S y) = _
    rw [hSy, hkκ]

/-- **Surgery along framed solid tori of an interior piece has a result.** -/
theorem Cobordism.exists_isSurgeryAlong {g f : ℕ} (M : Cobordism g f) (P : M.InteriorPiece)
    {ι : Type} {κ : ι → ℝ × ℂ → P.space.carrier} (h : IsFramedTubes P.space.orientation κ) :
    ∃ N : Cobordism g f, M.IsSurgeryAlong P κ N := by
  obtain ⟨_, hc, -, hinj⟩ := h
  exact M.exists_isSurgeryRelBoundary (fun i => P.map ∘ κ i)
    (fun x => P.isOrientedPiece.1.continuous.comp_continuousOn
      ((hc x).continuousOn.mono (prod_mono Subset.rfl ball_subset_closedBall)))
    fun x x' q hq q' hq' => P.isOrientedPiece.1.injective.eq_iff.trans
      (hinj x x' q (prod_mono Subset.rfl ball_subset_closedBall hq) q'
        (prod_mono Subset.rfl ball_subset_closedBall hq'))

/-- The solid tori of graph claspers with disjoint neighbourhoods are framed solid tori. -/
theorem isFramedTubes_sigma {W : Type*} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) 1 W]
    {o : Manifold.Orientation (𝓡 3) W} {β : Type} [Finite β] {γ : Set W}
    {G : β → GraphClasper o γ} {U : β → Set W}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → W}
    (hκ : ∀ i, (G i).IsSurgeryTube (U i) (κ i))
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    IsFramedTubes o fun x : (Σ i, Fin (G i).numEdges × Bool) => κ x.1 x.2 := by
  have h := fun i => (hκ i).isFramedTubes
  have hmem : ∀ i y, ∀ q ∈ (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1, κ i y q ∈ U i := by
    rintro i y ⟨t, w⟩ ⟨-, hw⟩
    exact (hκ i).apply_mem y t (mem_closedBall_zero_iff.1 hw)
  have := fun i => (h i).1
  refine ⟨inferInstance, fun x => (h x.1).2.1 x.2, fun x => (h x.1).2.2.1 x.2,
    fun ⟨i, y⟩ ⟨i', y'⟩ q hq q' hq' => ?_⟩
  rcases eq_or_ne i i' with rfl | hne
  · rw [(h i).2.2.2 y y' q hq q' hq']
    simp
  · refine iff_of_false (fun e => ?_) fun e => hne (congrArg Sigma.fst e.1)
    exact disjoint_left.1 (hd hne) (hmem i y q hq)
      ((show κ i y q = κ i' y' q' from e) ▸ hmem i' y' q' hq')

end FiniteTypeFoundations

end
