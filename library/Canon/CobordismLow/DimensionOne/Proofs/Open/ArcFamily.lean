import Canon.CobordismLow.DimensionOne.Proofs.Open.Arcs
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Kan
import Canon.CobordismLow.DimensionOne.Proofs.Setting

/-!
# The framed families of parametrised arcs

Arcs cut by intervals give, over each simplex of parameters, a family of framed bordisms without
compact pieces: the parts are given by the labels, and the framing is the velocity times the
speed.  It is natural in the simplex.

## Main definitions

* `CobordismLow.DimensionOne.Arcs.IsCut.simplex`: the framed family over a simplex of parameters.
-/

open CategoryTheory Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne.Arcs

variable {P : Type*} [TopologicalSpace P] {m : ℕ} {A : Arcs P m} {k : Fin 1 → ℕ}
  {D : IntervalData P (k 0)}

section Family

variable {l : ℕ} (hA : A.IsCut D) (g : C(Canon.TopologicalSimplex l, P))

/-- The family of the arcs cut by the intervals. -/
noncomputable def IsCut.family : BordismFamily 1 m k l where
  intervals := D.grid g
  part β := A.piece g D fun i ↦ A.label i = β
  isBordismFamily _ := hA.isBordismFamily_piece g _
  disjoint _ _ hne := Set.disjoint_left.2 fun _ ⟨_, _, _, hi, hu, he⟩ ⟨_, _, _, hi', hu', he'⟩ ↦
    hne (hi.symm.trans ((congrArg A.label (hA.inj hu hu'
      (Function.LeftInverse.injective projLinear_inclLinear (he.trans he'.symm))).1).trans hi'))

/-- The points of the family are those of all arcs over the box. -/
theorem IsCut.mem_total_family_iff (p : Point 1 l) :
    p ∈ (hA.family (k := k) g).total ↔ timeParam p ∈ (D.grid (k := k) g).box ∧
      ∃ i u, u ∈ Icc 0 (A.stop i) ∧ A.point i (u, g p.2) = p.1 := by
  simp only [BordismFamily.total, mem_iUnion]
  exact ⟨fun ⟨_, hb, i, u, _, hu, he⟩ ↦ ⟨hb, i, u, hu, he⟩,
    fun ⟨hb, i, u, hu, he⟩ ↦ ⟨A.label i, hb, i, u, rfl, hu, he⟩⟩

/-- The points of the family are the piece of all arcs. -/
theorem IsCut.total_family :
    (hA.family (k := k) g).total = A.piece (k := k) g D fun _ ↦ True :=
  Set.ext fun p ↦ (hA.mem_total_family_iff g p).trans <| and_congr_right fun _ ↦
    exists_congr fun _ ↦ exists_congr fun _ ↦ (by simp)

include hA in
/-- The family of arcs has no compact piece: the parameter has no maximum on a piece. -/
theorem IsCut.hasNoCompactPiece_family : HasNoCompactPiece (hA.family (k := k) g) := by
  intro s U hU hc
  by_contra hne
  set M := U ∩ memberAt (hA.family (k := k) g) s
  set T : Set (Fin A.num × ℝ) :=
    {x | x.2 ∈ Icc 0 (A.stop x.1) ∧ A.point x.1 (x.2, g s) ∈ M}
  have hcont : ∀ i, Continuous fun u ↦ A.point i (u, g s) := fun i ↦
    (inclLinear 1 A.coords).continuous.comp
      ((A.continuous_curve i).comp (Continuous.prodMk_left (g s)))
  have hTc : IsCompact T := by
    have h : T = ⋃ i, ({i} : Set (Fin A.num)) ×ˢ
        (Icc 0 (A.stop i) ∩ (fun u ↦ A.point i (u, g s)) ⁻¹' M) := by
      ext ⟨i, u⟩
      simp [T]
    exact h ▸ isCompact_iUnion fun i ↦
      isCompact_singleton.prod (isCompact_Icc.inter_right (hc.isClosed.preimage (hcont i)))
  obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨-, i₀, u₀, hu₀, he₀⟩ := (hA.mem_total_family_iff g (e, s)).1 he.2
  replace he₀ : A.point i₀ (u₀, g s) = e := he₀
  obtain ⟨⟨i, u⟩, ⟨hu, hmem⟩, hmax⟩ :=
    hTc.exists_isMaxOn ⟨(i₀, u₀), hu₀, (he₀.symm ▸ he : A.point i₀ (u₀, g s) ∈ M)⟩
      continuous_snd.continuousOn
  dsimp only at hu hmem
  have hbox := ((hA.mem_total_family_iff g (A.point i (u, g s), s)).1 hmem.2).1
  obtain ⟨-, hu₁⟩ := hA.mem_Ioo g hu (s := s) hbox
  have hopen : IsOpen {x : ℝ | A.point i (x, g s) ∈ U ∧
      timeParam (A.point i (x, g s), s) ∈ (D.grid (k := k) g).box ∧ x < A.stop i} :=
    (hU.preimage (hcont i)).inter <| ((IntervalGrid.isOpen_box _).preimage
      (continuous_timeParam.comp ((hcont i).prodMk continuous_const))).inter isOpen_Iio
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen u ⟨hmem.1, hbox, hu₁⟩
  obtain ⟨hU', hbox', hx⟩ := hball (show u + δ / 2 ∈ Metric.ball u δ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hT : (i, u + δ / 2) ∈ T :=
    ⟨⟨by linarith [hu.1], hx.le⟩, hU', (hA.mem_total_family_iff g _).2
      ⟨hbox', i, u + δ / 2, ⟨by linarith [hu.1], hx.le⟩, rfl⟩⟩
  have : u + δ / 2 ≤ u := hmax hT
  linarith

/-- The parameters of the points of arcs are homeomorphic to the points. -/
noncomputable def IsCut.pointHomeomorph : A.Param l ≃ₜ range (A.pointMap g) :=
  Topology.IsEmbedding.toHomeomorph (((A.continuous_pointMap g).isClosedEmbedding
    fun _ _ h ↦ traceMap_injective A g hA (inclPoint_injective h)).isEmbedding)

/-- The parameters under a point of the family. -/
noncomputable def IsCut.paramOf (p : (hA.family (k := k) g).total) : A.Param l :=
  (hA.pointHomeomorph g).symm ⟨p.1, by
    obtain ⟨x, -, hx⟩ := ((mem_piece_iff A g D _ p.1).1 ((hA.total_family g).subset p.2)).2
    exact ⟨x, hx⟩⟩

/-- The parameters under a point of the family depend continuously on it. -/
theorem IsCut.continuous_paramOf : Continuous (hA.paramOf (k := k) g) :=
  (hA.pointHomeomorph g).symm.continuous.comp (continuous_subtype_val.subtype_mk _)

/-- The parameters under a point give that point. -/
theorem IsCut.pointMap_paramOf (p : (hA.family (k := k) g).total) :
    A.pointMap g (hA.paramOf g p) = p.1 := by
  exact congrArg Subtype.val ((hA.pointHomeomorph g).apply_symm_apply _)

/-- The parameters under a point of an arc are the given ones. -/
theorem IsCut.paramOf_eq (p : (hA.family (k := k) g).total) {i : Fin A.num} {u : ℝ}
    (hu : u ∈ Icc 0 (A.stop i)) (he : A.point i (u, g p.1.2) = p.1.1) :
    hA.paramOf g p = ⟨(i, u, p.1.2), hu⟩ := by
  refine traceMap_injective A g hA (inclPoint_injective ?_)
  refine (hA.pointMap_paramOf g p).trans ?_
  rw [traceMap, inclPoint_eq]
  exact Prod.ext he.symm rfl

end Family

section Simplex

variable {a b : SimplexCategory} (hA : A.IsCut D) (g : C(Canon.TopologicalSimplex a.len, P))

/-- The framing of the family of arcs by the velocity times the speed. -/
noncomputable def IsCut.framing : Framing (hA.family (k := k) g).total where
  vec p _ :=
    let x := (hA.paramOf g p).1
    A.speed x.1 (x.2.1, g x.2.2) • inclLinear 1 A.coords (A.velocity x.1 (x.2.1, g x.2.2))
  continuous_vec := by
    have h : Continuous fun x : Fin A.num × ℝ × Canon.TopologicalSimplex a.len ↦
        A.speed x.1 (x.2.1, g x.2.2) •
          inclLinear 1 A.coords (A.velocity x.1 (x.2.1, g x.2.2)) :=
      continuous_prod_of_discrete_left.2 fun i ↦ by
        have hq : Continuous fun q : ℝ × Canon.TopologicalSimplex a.len ↦
            (q.1, g q.2) := by fun_prop
        exact ((A.speed i).continuous.comp hq).smul
          ((inclLinear 1 A.coords).continuous.comp ((A.continuous_velocity i).comp hq))
    exact continuous_pi fun _ ↦ h.comp (continuous_subtype_val.comp (hA.continuous_paramOf g))
  linearIndependent p := by
    refine linearIndependent_unique_iff.2 (smul_ne_zero (A.speed_pos _ _).ne' fun h ↦ ?_)
    exact hA.velocity_ne_zero (hA.paramOf g p).2
      (Function.LeftInverse.injective projLinear_inclLinear (h.trans (map_zero _).symm))
  span_eq p := by
    obtain ⟨hbox, i, u, hu, he⟩ := (hA.mem_total_family_iff g p.1).1 p.2
    have htan : verticalTangent (hA.family (k := k) g).total p.1 =
        Submodule.span ℝ {inclLinear 1 A.coords (A.velocity i (u, g p.1.2))} := by
      refine (congrArg (fun M ↦ verticalTangent M p.1) (hA.total_family g)).trans ?_
      exact hA.verticalTangent_piece g _ trivial hu he hbox
    rw [htan, range_unique, hA.paramOf_eq g p hu he]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (A.speed_pos _ _).ne') _

/-- The framed family of the arcs over a simplex of parameters. -/
noncomputable def IsCut.simplex : StructuredFamily (framingStructure 1) m k a :=
  ⟨hA.family g, hA.framing g⟩

/-- The family of arcs has no compact piece. -/
theorem IsCut.hasNoCompactPiece_simplex : HasNoCompactPiece (hA.simplex (k := k) g).1 :=
  hA.hasNoCompactPiece_family g

/-- The framing at a point of an arc. -/
theorem IsCut.vec_simplex (p : (hA.simplex (k := k) g).family.total) {i : Fin A.num} {u : ℝ}
    (hu : u ∈ Icc 0 (A.stop i)) (he : A.point i (u, g p.1.2) = p.1.1) :
    (hA.simplex (k := k) g).str.vec p 0 =
      A.speed i (u, g p.1.2) • inclLinear 1 A.coords (A.velocity i (u, g p.1.2)) := by
  change (fun x : Fin A.num × ℝ × Canon.TopologicalSimplex a.len ↦
      A.speed x.1 (x.2.1, g x.2.2) • inclLinear 1 A.coords (A.velocity x.1 (x.2.1, g x.2.2)))
    (hA.paramOf g p).1 = _
  rw [hA.paramOf_eq g p hu he]

/-- A framed family with the intervals, parts and vectors of the arcs is that of the arcs. -/
theorem IsCut.eq_simplex {σ : StructuredFamily (framingStructure 1) m k a}
    (hI : σ.family.intervals = D.grid g)
    (hpart : ∀ β, σ.family.part β = A.piece g D fun i ↦ A.label i = β)
    (hvec : ∀ (i : Fin A.num) (u : ℝ) (p : σ.family.total), u ∈ Icc 0 (A.stop i) →
      A.point i (u, g p.1.2) = p.1.1 → σ.str.vec p 0 =
        A.speed i (u, g p.1.2) • inclLinear 1 A.coords (A.velocity i (u, g p.1.2))) :
    σ = hA.simplex g := by
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext hI (funext hpart)) fun p hp hp' ↦
      funext fun j ↦ ?_
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  obtain ⟨-, i, u, hu, he⟩ := (hA.mem_total_family_iff g p).1 hp'
  exact (hvec i u ⟨p, hp⟩ hu he).trans (hA.vec_simplex g ⟨p, hp'⟩ hu he).symm

/-- Arcs whose points, vectors and intervals along two simplices of parameters agree give the same
framed family. -/
theorem IsCut.simplex_congr {Q : Type*} [TopologicalSpace Q] {B : Arcs Q m}
    {D' : IntervalData Q (k 0)} (hB : B.IsCut D') (g' : C(Canon.TopologicalSimplex a.len, Q))
    (e : Fin A.num ≃ Fin B.num) (hlabel : ∀ i, B.label (e i) = A.label i)
    (hstop : ∀ i, B.stop (e i) = A.stop i) (hI : D.grid (k := k) g = D'.grid g')
    (hpoint : ∀ i u s, B.point (e i) (u, g' s) = A.point i (u, g s))
    (hvec : ∀ i u s, B.speed (e i) (u, g' s) • inclLinear 1 B.coords (B.velocity (e i) (u, g' s)) =
      A.speed i (u, g s) • inclLinear 1 A.coords (A.velocity i (u, g s))) :
    hA.simplex (k := k) g = hB.simplex g' := by
  refine hB.eq_simplex g' hI (fun β ↦ Set.ext fun p ↦ ?_) fun i' u p hu he ↦ ?_
  · constructor
    · rintro ⟨hbox, i, u, hi, hu, he⟩
      exact ⟨hI ▸ hbox, e i, u, (hlabel i).trans hi, (hstop i).symm ▸ hu, (hpoint i u p.2).trans he⟩
    · rintro ⟨hbox, i', u, hi, hu, he⟩
      obtain ⟨i, rfl⟩ := e.surjective i'
      exact ⟨hI.symm ▸ hbox, i, u, (hlabel i).symm.trans hi, hstop i ▸ hu,
        (hpoint i u p.2).symm.trans he⟩
  · obtain ⟨i, rfl⟩ := e.surjective i'
    rw [hvec]
    exact hA.vec_simplex g p (hstop i ▸ hu) ((hpoint i u _).symm.trans he)

/-- The family of arcs is natural in the simplex of parameters. -/
theorem IsCut.simplex_comp_map (f : b ⟶ a) :
    hA.simplex (k := k) (g.comp (Canon.TopologicalSimplex.map f)) =
      (hA.simplex (k := k) g).reindex some (fun _ ↦ OrderHom.id) f := by
  refine (hA.eq_simplex _ rfl (fun β ↦ Set.ext fun p ↦ ?_) fun i u p hu he ↦ ?_).symm
  · constructor
    · rintro ⟨hbox, β', hβ, -, i, u, hi, hu, he⟩
      exact ⟨hbox, i, u, hi.trans (Option.some_injective _ hβ), hu, he⟩
    · rintro ⟨hbox, i, u, hi, hu, he⟩
      exact ⟨hbox, β, rfl, hbox, i, u, hi, hu, he⟩
  · exact hA.vec_simplex g _ hu he

end Simplex

end CobordismLow.DimensionOne.Arcs
