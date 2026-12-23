/-
Tests for the bigraded Khovanov homology of a link diagram.
-/
import Canon.BarNatan.GradedHomology
import Canon.BarNatan.KhovanovHomology.Sanity
import Canon.BarNatan.LinkCode.Sanity
import Canon.Lemmas.BarNatan.HopfChains

/-!
# Tests for the bigraded Khovanov homology

For every oriented link diagram and every homological degree `i`, the homology group `Hⁱ` is the
internal direct sum of its subgroups `H^{i,j}`: every class is, in only one way, a finite sum of
classes of different degrees `j`.  The orders of the crossings and of the states are harmless:
for two choices there is an isomorphism of the groups `Hⁱ` that carries the subgroups `H^{i,j}`
onto each other.

The groups `H^{i,j}` of the diagrams without crossings: for `n` disjoint circles the group
`H^{0,j}` is free on the sets `S` of circles with `n - 2 |S| = j`, the circles of `S` carrying
`v₋` and the others `v₊`, and all other groups vanish.  In particular the empty diagram has the
integers in the bidegree `(0, 0)`, and the round circle has the integers in the bidegrees
`(0, 1)` and `(0, -1)`; in every bidegree these groups are those of `KhovanovB.homology`.

The degree shift is tested on the two standard diagrams of the Hopf link.  With both crossings
positive the homology is that of `1 + q² + t² q⁴ + t² q⁶`: the class of the state in which both
loops of the top smoothing carry `v₊` lies in `H^{2,6}`, which is the highest group of
homological degree `2`, and the class of the state in which both loops of the bottom smoothing
carry `v₋` lies in `H^{0,0}`, the lowest group of homological degree `0`.  With both crossings
negative the same two classes lie in `H^{0,0}`, the highest group of homological degree `0`, and
in `H^{-2,-6}`, the lowest group of homological degree `-2`.
-/

namespace BarNatan

namespace GradedHomologySanity

open CategoryTheory KhovanovHomologySanity

/-- **The Khovanov homology of a link diagram is bigraded.**  For every oriented link diagram
and every homological degree `i`, the group `Hⁱ` is the internal direct sum of its subgroups
`H^{i,j}`: every class is a finite sum of classes of different degrees `j`, in only one way. -/
theorem isInternal_khovanovHomologyPart (D : OrientedTangleDiagram [])
    (lo : LinearOrder D.Crossing) (so : LinearOrder D.State) (i : ℤ) :
    DirectSum.IsInternal fun j : ℤ => khovanovHomologyPart D lo so i j := by
  obtain ⟨h, hΩ⟩ := exists_toKob_obj_khovanovBracket D lo so
  unfold khovanovHomologyPart
  generalize (toKob 0).obj (khovanovBracket D lo so) = Ω at hΩ ⊢
  subst hΩ
  exact isInternal_map_comap_cubeComplex D h lo so D.numNegative i D.numPositive D.numNegative

/-- **The orders of the crossings and of the states are harmless.**  For two choices of these
orders there is an isomorphism between the homology groups `Hⁱ` of an oriented link diagram that
carries every subgroup `H^{i,j}` for the first choice onto the subgroup `H^{i,j}` for the
second. -/
theorem exists_linearEquiv_map_khovanovHomologyPart (D : OrientedTangleDiagram [])
    (lo lo' : LinearOrder D.Crossing) (so so' : LinearOrder D.State) (i : ℤ) :
    ∃ e : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj
          ⟨(toKob 0).obj (khovanovBracket D lo so)⟩ ≃ₗ[ℤ]
        (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj
          ⟨(toKob 0).obj (khovanovBracket D lo' so')⟩,
      ∀ j : ℤ, (khovanovHomologyPart D lo so i j).map (e : _ →ₗ[ℤ] _) =
        khovanovHomologyPart D lo' so' i j := by
  obtain ⟨h, hΩ⟩ := exists_toKob_obj_khovanovBracket D lo so
  obtain ⟨h', hΩ'⟩ := exists_toKob_obj_khovanovBracket D lo' so'
  unfold khovanovHomologyPart
  generalize (toKob 0).obj (khovanovBracket D lo so) = Ω at hΩ ⊢
  generalize (toKob 0).obj (khovanovBracket D lo' so') = Ω' at hΩ' ⊢
  subst hΩ hΩ'
  obtain ⟨e, he⟩ :=
    exists_linearEquiv_map_map_comap_cubeComplex D h lo so lo' so' D.numNegative i
  exact ⟨e, fun j => he _⟩

/-- The groups `H^{i,j}` of an oriented link diagram for two choices of the orders of the
crossings and of the states are isomorphic. -/
theorem nonempty_khovanovHomologyPart_linearEquiv (D : OrientedTangleDiagram [])
    (lo lo' : LinearOrder D.Crossing) (so so' : LinearOrder D.State) (i j : ℤ) :
    Nonempty (khovanovHomologyPart D lo so i j ≃ₗ[ℤ] khovanovHomologyPart D lo' so' i j) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_map_khovanovHomologyPart D lo lo' so so' i
  let f : khovanovHomologyPart D lo so i j ≃+ khovanovHomologyPart D lo' so' i j :=
    { toFun := fun x => ⟨e x.1, (he j).le (Submodule.mem_map_of_mem x.2)⟩
      invFun := fun y => ⟨e.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := (he j).ge y.2
        rw [← hxy]
        exact (congrArg (· ∈ khovanovHomologyPart D lo so i j) (e.symm_apply_apply x)).mpr hx⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (e.map_add x.1 y.1) }
  exact ⟨f.toIntLinearEquiv⟩

/-- For a diagram without crossings, made of `n` closed curves, the homology in degree `0` of a
formal complex equal to its bracket is the free abelian group on the sets of closed curves, and
the part of degree `q` is made of the combinations of the sets `S` with `n - 2 |S| = q`: the
curves of `S` carry `v₋` and the others carry `v₊`. -/
theorem exists_linearEquiv_homologyPart_of_crossingless (T : OrientedTangleDiagram [])
    (hT : T.numCrossings = 0) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)
    (Ω : Kom (Mat_ (Cob3l 0))) (hΩ : Ω = bracket T lo so) :
    ∃ e : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).obj ⟨Ω⟩ ≃ₗ[ℤ]
        (Finset (Fin T.arcs.loops) → ℤ),
      ∀ (q : ℤ) (x : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).obj ⟨Ω⟩),
        x ∈ homologyPart Ω 0 q ↔ ∀ S, e x S ≠ 0 → (T.arcs.loops : ℤ) - 2 * S.card = q := by
  obtain ⟨h, hb⟩ := exists_bracket_eq_of_crossingless T hT lo so
  rw [hb] at hΩ
  subst hΩ
  have hE : IsEmpty T.Crossing := by
    unfold TangleDiagram.Crossing
    rw [hT]
    infer_instance
  have hcard : (Fintype.card T.Crossing : ℤ) = 0 := by
    rw [Fintype.card_eq_zero]
    rfl
  obtain ⟨e₁, he₁⟩ := exists_linearEquiv_map_comap_eq_map
    (tqftComplex ⟨cubeComplex T.cubeEdgeMap h lo so 0, finiteLength_cubeComplex _ h lo so _⟩) 0
    (cubeComplex_d_eq_zero_of_tgt T h lo so 0 0 (0 + 1) (Or.inr (by omega)))
    (cubeComplex_d_eq_zero_of_src T h lo so 0 (0 - 1) 0 (Or.inl (by omega)))
  have hc : (cubeLayer T.Crossing 0 0).card = 1 := by
    have : cubeLayer T.Crossing 0 0 = Finset.univ := by
      refine Finset.filter_true_of_mem fun s _ => ?_
      have : cubeHeight s = 0 :=
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => isEmptyElim c)
      rw [this]
      rfl
    rw [this, Finset.card_univ]
    exact Fintype.card_unique
  let hU : Unique (Fin (cubeLayer T.Crossing 0 0).card) :=
    ⟨⟨⟨0, by omega⟩⟩, fun a => Fin.ext (by have := a.isLt; omega)⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : (tqftComplex ⟨cubeComplex T.cubeEdgeMap h lo so 0,
      finiteLength_cubeComplex _ h lo so _⟩).X 0 ≃ₗ[ℤ]
      (khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so 0 0 default)))).carrier, ∀ q z,
      z ∈ homogeneousChains ⟨cubeComplex T.cubeEdgeMap h lo so 0,
        finiteLength_cubeComplex _ h lo so _⟩ 0 q ↔
      e z ∈ (khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so 0 0 default)))).part q := by
    obtain ⟨e, he⟩ := exists_linearEquiv_mem_iInf_comap_π_iff
      fun p : Fin (cubeLayer T.Crossing 0 0).card =>
        (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of (T.smoothing (cubeVertex so 0 0 p)))
    exact ⟨e, fun q z => he (fun p =>
      (khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so 0 0 p)))).part q) z⟩
  let s₀ : T.State := cubeVertex so 0 0 default
  have hS : IsEmpty (T.arcs.SubstLoop fun c =>
      (crossingSmoothing (T.oddOver c) (s₀ c)).toArcDiagram) := by
    refine ⟨fun γ => ?_⟩
    obtain ⟨c, -⟩ := γ
    induction c using Quotient.inductionOn with
    | _ z =>
      rcases z with (q | ⟨c, -⟩) | ⟨c, -⟩
      · exact q.elim0
      · exact isEmptyElim c
      · exact isEmptyElim c
  have hSig : IsEmpty (Σ c : T.Crossing, (crossingSmoothing (T.oddOver c) (s₀ c)).Loop) :=
    ⟨fun x => isEmptyElim x.1⟩
  let eL : (T.smoothing s₀).Loop ≃ Fin T.arcs.loops := Equiv.sumEmpty _ _
  let e₃ : (khovanovTQFT.obj (Cob3l.of (T.smoothing s₀))).carrier ≃ₗ[ℤ]
      (Finset (Fin T.arcs.loops) → ℤ) :=
    LinearEquiv.funCongrLeft ℤ ℤ (Equiv.finsetCongr eL.symm)
  have hcL : (Fintype.card (T.smoothing s₀).Loop : ℤ) = T.arcs.loops := by
    rw [Fintype.card_congr eL, Fintype.card_fin]
  refine ⟨e₁.symm.trans (e₂.trans e₃), fun q x => ?_⟩
  refine (congrArg (x ∈ ·) (he₁ (homogeneousChains _ 0 q))).to_iff.trans ?_
  constructor
  · rintro ⟨z, hz, rfl⟩ S hS
    have h2 : (e₁.symm.trans (e₂.trans e₃)) (e₁ z) S =
        e₂ z (Equiv.finsetCongr eL.symm S) := by
      change e₃ (e₂ (e₁.symm (e₁ z))) S = _
      rw [e₁.symm_apply_apply]
      rfl
    have h1 := (mem_part_iff (T.smoothing s₀) q (e₂ z)).1 ((he₂ q z).1 hz)
      (Equiv.finsetCongr eL.symm S) (by rwa [← h2])
    rw [← h1, hcL, Equiv.finsetCongr_apply, Finset.card_map]
  · intro hx
    refine ⟨e₁.symm x, (he₂ q _).2 ((mem_part_iff (T.smoothing s₀) q _).2 fun S hS => ?_),
      e₁.apply_symm_apply x⟩
    have h2 : (e₁.symm.trans (e₂.trans e₃)) x (Equiv.finsetCongr eL S) =
        e₂ (e₁.symm x) S := by
      change e₂ (e₁.symm x) (Equiv.finsetCongr eL.symm (Equiv.finsetCongr eL S)) = _
      rw [← Equiv.finsetCongr_symm, Equiv.symm_apply_apply]
    have h1 := hx (Equiv.finsetCongr eL S) fun h0 => hS (h2.symm.trans h0)
    rw [← h1, hcL, Equiv.finsetCongr_apply, Finset.card_map]

/-- Without crossings the cube of a diagram is a point, and the formal bracket of the diagram,
regarded within `Kob`, is the formal complex `bracket T lo so` of that cube. -/
theorem toKob_obj_khovanovBracket_of_crossingless (T : OrientedTangleDiagram [])
    (hT : T.numCrossings = 0) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    (toKob 0).obj (khovanovBracket T lo so) = bracket T lo so := by
  have : IsEmpty T.Crossing := by
    unfold TangleDiagram.Crossing
    rw [hT]
    infer_instance
  have hheight : ∀ s : T.State, cubeHeight s = 0 := fun s =>
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => isEmptyElim c)
  have hcomm : IsCommCube T.cubeFreeMap := by
    intro s s₁ s₂ t h
    have := h.2
    rw [hheight, hheight] at this
    omega
  exact toKob_obj_khovanovBracket_of_isCommCube T hcomm lo so

/-- **The Khovanov homology of a diagram without crossings.**  For a diagram made of `n` closed
curves, `H⁰` is the free abelian group on the sets of closed curves, and `H^{0,j}` is made of the
combinations of the sets `S` with `n - 2 |S| = j`: the curves of `S` carry `v₋`, of degree `-1`,
and the others carry `v₊`, of degree `1`. -/
theorem exists_linearEquiv_khovanovHomologyPart_of_crossingless (T : OrientedTangleDiagram [])
    (hT : T.numCrossings = 0) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    ∃ e : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).obj
        ⟨(toKob 0).obj (khovanovBracket T lo so)⟩ ≃ₗ[ℤ] (Finset (Fin T.arcs.loops) → ℤ),
      ∀ (j : ℤ) (x : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).obj
          ⟨(toKob 0).obj (khovanovBracket T lo so)⟩),
        x ∈ khovanovHomologyPart T lo so 0 j ↔
          ∀ S, e x S ≠ 0 → (T.arcs.loops : ℤ) - 2 * S.card = j := by
  obtain ⟨e, he⟩ := exists_linearEquiv_homologyPart_of_crossingless T hT lo so _
    (toKob_obj_khovanovBracket_of_crossingless T hT lo so)
  have hE : IsEmpty (Fin T.numCrossings) := by
    rw [hT]
    infer_instance
  have hp : T.numPositive = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => isEmptyElim c)
  have hn : T.numNegative = 0 :=
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => isEmptyElim c)
  refine ⟨e, fun j x => ?_⟩
  have hj : j - ((0 : ℤ) + T.numPositive - T.numNegative) = j := by
    rw [hp, hn]
    simp
  unfold khovanovHomologyPart
  rw [hj]
  exact he j x

/-- Outside the homological degree `0`, all the groups `H^{i,j}` of a diagram without crossings
vanish. -/
theorem khovanovHomologyPart_eq_bot_of_crossingless (T : OrientedTangleDiagram [])
    (hT : T.numCrossings = 0) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (i j : ℤ)
    (hi : i ≠ 0) : khovanovHomologyPart T lo so i j = ⊥ := by
  have h0 := (diagramHomology_of_crossingless T hT lo so).1 i hi
  unfold diagramHomology at h0
  rw [← toKob_obj_khovanovBracket_of_crossingless T hT lo so] at h0
  have hs : Subsingleton ((homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) i).obj
      ⟨(toKob 0).obj (khovanovBracket T lo so)⟩) :=
    ModuleCat.subsingleton_of_isZero h0
  exact Subsingleton.elim _ _

/-- For a diagram without crossings made of `n` closed curves, the group `H^{0,j}` is free on the
sets `S` of closed curves with `n - 2 |S| = j`. -/
theorem nonempty_khovanovHomologyPart_linearEquiv_of_crossingless (T : OrientedTangleDiagram [])
    (hT : T.numCrossings = 0) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (j : ℤ) :
    Nonempty (khovanovHomologyPart T lo so 0 j ≃ₗ[ℤ]
      ({S : Finset (Fin T.arcs.loops) // (T.arcs.loops : ℤ) - 2 * S.card = j} → ℤ)) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_khovanovHomologyPart_of_crossingless T hT lo so
  let f : khovanovHomologyPart T lo so 0 j →ₗ[ℤ]
      ({S : Finset (Fin T.arcs.loops) // (T.arcs.loops : ℤ) - 2 * S.card = j} → ℤ) :=
    { toFun := fun x S => e x.1 S.1
      map_add' := fun x y => funext fun S => congrFun (e.map_add x.1 y.1) S.1
      map_smul' := fun a x => funext fun S => by
        simp }
  refine ⟨LinearEquiv.ofBijective f ⟨fun x y hxy => ?_, fun w => ?_⟩⟩
  · refine Subtype.ext (e.injective (funext fun S => ?_))
    by_cases hS : (T.arcs.loops : ℤ) - 2 * S.card = j
    · exact congrFun hxy ⟨S, hS⟩
    · have hx : e x.1 S = 0 := by
        by_contra h
        exact hS ((he j x.1).1 x.2 S h)
      have hy : e y.1 S = 0 := by
        by_contra h
        exact hS ((he j y.1).1 y.2 S h)
      rw [hx, hy]
  · classical
    let v : Finset (Fin T.arcs.loops) → ℤ := fun S =>
      if h : (T.arcs.loops : ℤ) - 2 * S.card = j then w ⟨S, h⟩ else 0
    have hv : e.symm v ∈ khovanovHomologyPart T lo so 0 j := by
      refine (he j _).2 fun S hS => ?_
      rw [e.apply_symm_apply] at hS
      by_contra h
      exact hS (dif_neg h)
    refine ⟨⟨e.symm v, hv⟩, funext fun S => ?_⟩
    change e (e.symm v) S.1 = w S
    rw [e.apply_symm_apply]
    exact dif_pos S.2

/-- The homology in degree `0` of the diagram of `n` disjoint circles is the free abelian group
on the sets of circles, and `H^{0,j}` is made of the combinations of the sets `S` with
`n - 2 |S| = j`. -/
theorem exists_linearEquiv_khovanovHomologyPart_unlink (n : ℕ)
    (lo : LinearOrder (unlink n).Crossing) (so : LinearOrder (unlink n).State) :
    ∃ e : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).obj
        ⟨(toKob 0).obj (khovanovBracket (unlink n) lo so)⟩ ≃ₗ[ℤ] (Finset (Fin n) → ℤ),
      ∀ (j : ℤ) (x : (homology (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) 0).obj
          ⟨(toKob 0).obj (khovanovBracket (unlink n) lo so)⟩),
        x ∈ khovanovHomologyPart (unlink n) lo so 0 j ↔
          ∀ S, e x S ≠ 0 → (n : ℤ) - 2 * S.card = j :=
  exists_linearEquiv_khovanovHomologyPart_of_crossingless (unlink n) rfl lo so

/-- **The Khovanov homology of the unlink.**  The group `H^{0,j}` of the diagram of `n` disjoint
circles is free on the sets `S` of circles with `n - 2 |S| = j`; its rank is the coefficient of
`q^j` in `(q + q⁻¹)^n`. -/
theorem nonempty_khovanovHomologyPart_unlink_linearEquiv (n : ℕ)
    (lo : LinearOrder (unlink n).Crossing) (so : LinearOrder (unlink n).State) (j : ℤ) :
    Nonempty (khovanovHomologyPart (unlink n) lo so 0 j ≃ₗ[ℤ]
      ({S : Finset (Fin n) // (n : ℤ) - 2 * S.card = j} → ℤ)) :=
  nonempty_khovanovHomologyPart_linearEquiv_of_crossingless (unlink n) rfl lo so j

/-- **The empty link diagram** has the integers in the bidegree `(0, 0)` and nothing in the other
bidegrees. -/
theorem khovanovHomologyPart_empty (lo : LinearOrder (unlink 0).Crossing)
    (so : LinearOrder (unlink 0).State) :
    khovanovHomologyPart (unlink 0) lo so 0 0 = ⊤ ∧
      Nonempty (khovanovHomologyPart (unlink 0) lo so 0 0 ≃ₗ[ℤ] ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 0) → khovanovHomologyPart (unlink 0) lo so i j = ⊥ := by
  obtain ⟨e, he⟩ := exists_linearEquiv_khovanovHomologyPart_unlink 0 lo so
  refine ⟨?_, ?_, fun i j hij => ?_⟩
  · refine eq_top_iff.2 fun x _ => (he 0 x).2 fun S _ => ?_
    obtain rfl : S = ∅ := Subsingleton.elim _ _
    rfl
  · obtain ⟨f⟩ := nonempty_khovanovHomologyPart_unlink_linearEquiv 0 lo so 0
    have hU : Unique {S : Finset (Fin 0) // ((0 : ℕ) : ℤ) - 2 * S.card = 0} :=
      ⟨⟨⟨∅, rfl⟩⟩, fun S => Subtype.ext (Subsingleton.elim _ _)⟩
    exact ⟨f.trans (LinearEquiv.funUnique _ ℤ ℤ)⟩
  · by_cases hi : i = 0
    · subst hi
      have hj : j ≠ 0 := fun h => hij (by rw [h])
      refine eq_bot_iff.2 fun x hx => ?_
      have h1 := (he j x).1 hx
      have h2 : e x = 0 := funext fun S => by
        by_contra h
        obtain rfl : S = ∅ := Subsingleton.elim _ _
        exact hj (h1 ∅ h).symm
      exact (Submodule.mem_bot ℤ).2 (e.map_eq_zero_iff.1 h2)
    · exact khovanovHomologyPart_eq_bot_of_crossingless (unlink 0) rfl lo so i j hi

/-- **The round circle** has the integers in the bidegrees `(0, 1)` and `(0, -1)`, for `v₊` and
`v₋`, and nothing in the other bidegrees. -/
theorem khovanovHomologyPart_circle (lo : LinearOrder (unlink 1).Crossing)
    (so : LinearOrder (unlink 1).State) :
    Nonempty (khovanovHomologyPart (unlink 1) lo so 0 1 ≃ₗ[ℤ] ℤ) ∧
      Nonempty (khovanovHomologyPart (unlink 1) lo so 0 (-1) ≃ₗ[ℤ] ℤ) ∧
      ∀ i j : ℤ, (i, j) ≠ (0, 1) → (i, j) ≠ (0, -1) →
        khovanovHomologyPart (unlink 1) lo so i j = ⊥ := by
  obtain ⟨e, he⟩ := exists_linearEquiv_khovanovHomologyPart_unlink 1 lo so
  refine ⟨?_, ?_, fun i j h1 h2 => ?_⟩
  · obtain ⟨f⟩ := nonempty_khovanovHomologyPart_unlink_linearEquiv 1 lo so 1
    have hU : Unique {S : Finset (Fin 1) // ((1 : ℕ) : ℤ) - 2 * S.card = 1} :=
      ⟨⟨⟨∅, rfl⟩⟩, fun S => Subtype.ext (by
        have := S.2
        revert this
        generalize S.1 = A
        revert A
        decide)⟩
    exact ⟨f.trans (LinearEquiv.funUnique _ ℤ ℤ)⟩
  · obtain ⟨f⟩ := nonempty_khovanovHomologyPart_unlink_linearEquiv 1 lo so (-1)
    have hU : Unique {S : Finset (Fin 1) // ((1 : ℕ) : ℤ) - 2 * S.card = -1} :=
      ⟨⟨⟨{0}, rfl⟩⟩, fun S => Subtype.ext (by
        have := S.2
        revert this
        generalize S.1 = A
        revert A
        decide)⟩
    exact ⟨f.trans (LinearEquiv.funUnique _ ℤ ℤ)⟩
  · by_cases hi : i = 0
    · subst hi
      have hj1 : j ≠ 1 := fun h => h1 (by rw [h])
      have hj2 : j ≠ -1 := fun h => h2 (by rw [h])
      refine eq_bot_iff.2 fun x hx => ?_
      have h3 := (he j x).1 hx
      have h4 : e x = 0 := funext fun S => by
        by_contra h
        have h5 := h3 S h
        have h6 : S.card ≤ 1 := Finset.card_le_univ S
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h6 with h7 | h7
        · rw [h7] at h5
          exact hj1 (by rw [← h5]; rfl)
        · rw [h7] at h5
          exact hj2 (by rw [← h5]; rfl)
      exact (Submodule.mem_bot ℤ).2 (e.map_eq_zero_iff.1 h4)
    · exact khovanovHomologyPart_eq_bot_of_crossingless (unlink 1) rfl lo so i j hi

/-- The homology of the round circle in degree `0` is the direct sum of its parts of the degrees
`1` and `-1`. -/
theorem isCompl_khovanovHomologyPart_circle (lo : LinearOrder (unlink 1).Crossing)
    (so : LinearOrder (unlink 1).State) :
    IsCompl (khovanovHomologyPart (unlink 1) lo so 0 1)
      (khovanovHomologyPart (unlink 1) lo so 0 (-1)) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_khovanovHomologyPart_unlink 1 lo so
  have hcard : ∀ S : Finset (Fin 1), ((1 : ℕ) : ℤ) - 2 * S.card = 1 ∨
      ((1 : ℕ) : ℤ) - 2 * S.card = -1 := by decide
  have hne : ∀ S : Finset (Fin 1), ¬ (((1 : ℕ) : ℤ) - 2 * S.card = 1 ∧
      ((1 : ℕ) : ℤ) - 2 * S.card = -1) := by decide
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    refine e.map_eq_zero_iff.1 (funext fun S => ?_)
    by_contra h
    exact hne S ⟨(he 1 x).1 hx S h, (he (-1) x).1 hx' S h⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    classical
    let v : Finset (Fin 1) → ℤ := fun S => if ((1 : ℕ) : ℤ) - 2 * S.card = 1 then e x S else 0
    let w : Finset (Fin 1) → ℤ := fun S => if ((1 : ℕ) : ℤ) - 2 * S.card = 1 then 0 else e x S
    have hvw : x = e.symm v + e.symm w := by
      rw [← e.symm.map_add, LinearEquiv.eq_symm_apply]
      funext S
      change e x S = v S + w S
      by_cases h : ((1 : ℕ) : ℤ) - 2 * S.card = 1
      · rw [show v S = e x S from if_pos h, show w S = 0 from if_pos h, add_zero]
      · rw [show v S = 0 from if_neg h, show w S = e x S from if_neg h, zero_add]
    rw [hvw]
    refine Submodule.add_mem_sup ((he 1 _).2 fun S hS => ?_) ((he (-1) _).2 fun S hS => ?_)
    · rw [e.apply_symm_apply] at hS
      by_contra h
      exact hS (if_neg h)
    · rw [e.apply_symm_apply] at hS
      rcases hcard S with h | h
      · exact absurd (if_pos h) hS
      · exact h

/-- A bidegree of the round circle without classes: the vector `v₊` is not of degree `0`. -/
theorem khovanovHomologyPart_circle_zero (lo : LinearOrder (unlink 1).Crossing)
    (so : LinearOrder (unlink 1).State) : khovanovHomologyPart (unlink 1) lo so 0 0 = ⊥ :=
  (khovanovHomologyPart_circle lo so).2.2 0 0 (by decide) (by decide)

/-- On the empty diagram and on the round circle, the groups `H^{i,j}` are, in every bidegree,
the Khovanov homology groups `KhovanovB.homology` of the planar codes over the integers. -/
theorem nonempty_khovanovHomologyPart_linearEquiv_khovanov (i j : ℤ) :
    (∀ (lo : LinearOrder (unlink 0).Crossing) (so : LinearOrder (unlink 0).State)
        (o : (Diagram.Example.unlink 0).Orientation),
        Nonempty (khovanovHomologyPart (unlink 0) lo so i j ≃ₗ[ℤ]
          KhovanovB.homology ℤ (Diagram.Example.unlink 0) o i j)) ∧
      ∀ (lo : LinearOrder (unlink 1).Crossing) (so : LinearOrder (unlink 1).State)
        (o : Diagram.Example.unknot.Orientation),
        Nonempty (khovanovHomologyPart (unlink 1) lo so i j ≃ₗ[ℤ]
          KhovanovB.homology ℤ Diagram.Example.unknot o i j) := by
  constructor
  · intro lo so o
    obtain ⟨-, ⟨e⟩, h0⟩ := khovanovHomologyPart_empty lo so
    obtain ⟨⟨e'⟩, h0'⟩ := KhovanovB.HomologySanity.homology_empty ℤ o
    by_cases hij : (i, j) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
      exact ⟨e.trans e'.symm⟩
    · have := h0' i j hij
      have hs : Subsingleton (khovanovHomologyPart (unlink 0) lo so i j) := by
        rw [h0 i j hij]
        infer_instance
      exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · intro lo so o
    obtain ⟨⟨e₁⟩, ⟨e₂⟩, h0⟩ := khovanovHomologyPart_circle lo so
    obtain ⟨⟨e₁'⟩, ⟨e₂'⟩⟩ := KhovanovB.HomologySanity.homology_unknot ℤ o
    by_cases h1 : (i, j) = (0, 1)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      exact ⟨e₁.trans e₁'.symm⟩
    · by_cases h2 : (i, j) = (0, -1)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
        exact ⟨e₂.trans e₂'.symm⟩
      · have := KhovanovB.HomologySanity.homology_unknot_eq_zero ℤ o i j ⟨h1, h2⟩
        have hs : Subsingleton (khovanovHomologyPart (unlink 1) lo so i j) := by
          rw [h0 i j h1 h2]
          infer_instance
        exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-! ### The Hopf link: the degree shift -/

/-- The standard diagrams of the Hopf link used here are those of the tests of the link diagram
drawn by a tangle diagram, where they are read as planar link diagrams with two components: both
crossings positive, of writhe `2`, or, with one curve reversed, both negative, of writhe `-2`. -/
theorem hopfLink_eq : hopfLink true = LinkCodeSanity.hopf ∧
    hopfLink false = LinkCodeSanity.hopfRev ∧
    (OrientedTangleDiagram.toCode (hopfLink true)).1.numComponentsB = 2 ∧
    (OrientedTangleDiagram.toCode (hopfLink true)).1.writhe
      (OrientedTangleDiagram.toCode (hopfLink true)).2 = 2 ∧
    (OrientedTangleDiagram.toCode (hopfLink false)).1.writhe
      (OrientedTangleDiagram.toCode (hopfLink false)).2 = -2 :=
  ⟨rfl, rfl, LinkCodeSanity.toCode_hopf.2.1, LinkCodeSanity.toCode_hopf.2.2.1,
    LinkCodeSanity.toCode_hopf.2.2.2⟩

/-- **The positive Hopf link, top degree.**  Both crossings are positive, so the top of the cube
is in homological degree `2`, where the degrees of the field theory are raised by `2 + 2 - 0`.
The state in which both loops carry `v₊`, of degree `2`, gives a nonzero class of `H^{2,6}`, and
`H^{2,j}` vanishes for `j > 6`. -/
theorem khovanovHomologyPart_hopfLink_true_top (lo : LinearOrder (hopfLink true).Crossing)
    (so : LinearOrder (hopfLink true).State) :
    khovanovHomologyPart (hopfLink true) lo so 2 6 ≠ ⊥ ∧
      ∀ j : ℤ, 6 < j → khovanovHomologyPart (hopfLink true) lo so 2 j = ⊥ := by
  obtain ⟨h, hΩ⟩ := exists_toKob_obj_khovanovBracket (hopfLink true) lo so
  have hp := hopfLink_numPositive.1
  have hn := hopfLink_numPositive.2.1
  refine ⟨?_, fun j hj => ?_⟩
  · have hq : (6 : ℤ) - (2 + (hopfLink true).numPositive - (hopfLink true).numNegative) = 2 := by
      rw [hp, hn]
      norm_num
    unfold khovanovHomologyPart
    rw [hq]
    generalize (toKob 0).obj (khovanovBracket (hopfLink true) lo so) = Ω at hΩ ⊢
    subst hΩ
    exact hopfLink_map_comap_top true h lo so _ 1 2 (by norm_num) (by rw [hn]; norm_num)
  · unfold khovanovHomologyPart
    generalize (toKob 0).obj (khovanovBracket (hopfLink true) lo so) = Ω at hΩ ⊢
    subst hΩ
    refine hopfLink_map_comap_eq_bot true h lo so _ 2 _ ?_
    rw [hp, hn]
    exact lt_abs.2 (Or.inl (by push_cast; omega))

/-- **The positive Hopf link, bottom degree.**  The bottom of the cube is in homological degree
`0`, where the degrees of the field theory are raised by `0 + 2 - 0`.  The state in which both
loops carry `v₋`, of degree `-2`, gives a nonzero class of `H^{0,0}`, and `H^{0,j}` vanishes for
`j < 0`. -/
theorem khovanovHomologyPart_hopfLink_true_bottom (lo : LinearOrder (hopfLink true).Crossing)
    (so : LinearOrder (hopfLink true).State) :
    khovanovHomologyPart (hopfLink true) lo so 0 0 ≠ ⊥ ∧
      ∀ j : ℤ, j < 0 → khovanovHomologyPart (hopfLink true) lo so 0 j = ⊥ := by
  obtain ⟨h, hΩ⟩ := exists_toKob_obj_khovanovBracket (hopfLink true) lo so
  have hp := hopfLink_numPositive.1
  have hn := hopfLink_numPositive.2.1
  refine ⟨?_, fun j hj => ?_⟩
  · have hq : (0 : ℤ) - (0 + (hopfLink true).numPositive - (hopfLink true).numNegative) = -2 := by
      rw [hp, hn]
      norm_num
    unfold khovanovHomologyPart
    rw [hq]
    generalize (toKob 0).obj (khovanovBracket (hopfLink true) lo so) = Ω at hΩ ⊢
    subst hΩ
    exact hopfLink_map_comap_bottom true h lo so _ 0 (by rw [hn]; norm_num)
  · unfold khovanovHomologyPart
    generalize (toKob 0).obj (khovanovBracket (hopfLink true) lo so) = Ω at hΩ ⊢
    subst hΩ
    refine hopfLink_map_comap_eq_bot true h lo so _ 0 _ ?_
    rw [hp, hn]
    exact lt_abs.2 (Or.inr (by push_cast; omega))

/-- **The negative Hopf link, top degree.**  Both crossings are negative, so the top of the cube
is in homological degree `0`, where the degrees of the field theory are raised by `0 + 0 - 2`.
The state in which both loops carry `v₊` gives a nonzero class of `H^{0,0}`, and `H^{0,j}`
vanishes for `j > 0`. -/
theorem khovanovHomologyPart_hopfLink_false_top (lo : LinearOrder (hopfLink false).Crossing)
    (so : LinearOrder (hopfLink false).State) :
    khovanovHomologyPart (hopfLink false) lo so 0 0 ≠ ⊥ ∧
      ∀ j : ℤ, 0 < j → khovanovHomologyPart (hopfLink false) lo so 0 j = ⊥ := by
  obtain ⟨h, hΩ⟩ := exists_toKob_obj_khovanovBracket (hopfLink false) lo so
  have hp := hopfLink_numPositive.2.2.1
  have hn := hopfLink_numPositive.2.2.2
  refine ⟨?_, fun j hj => ?_⟩
  · have hq : (0 : ℤ) - (0 + (hopfLink false).numPositive - (hopfLink false).numNegative) = 2 := by
      rw [hp, hn]
      norm_num
    unfold khovanovHomologyPart
    rw [hq]
    generalize (toKob 0).obj (khovanovBracket (hopfLink false) lo so) = Ω at hΩ ⊢
    subst hΩ
    exact hopfLink_map_comap_top false h lo so _ (-1) 0 (by norm_num) (by rw [hn]; norm_num)
  · unfold khovanovHomologyPart
    generalize (toKob 0).obj (khovanovBracket (hopfLink false) lo so) = Ω at hΩ ⊢
    subst hΩ
    refine hopfLink_map_comap_eq_bot false h lo so _ 0 _ ?_
    rw [hp, hn]
    exact lt_abs.2 (Or.inl (by push_cast; omega))

/-- **The negative Hopf link, bottom degree.**  The bottom of the cube is in homological degree
`-2`, where the degrees of the field theory are raised by `-2 + 0 - 2`.  The state in which both
loops carry `v₋`, of degree `-2`, gives a nonzero class of `H^{-2,-6}`, and `H^{-2,j}` vanishes
for `j < -6`. -/
theorem khovanovHomologyPart_hopfLink_false_bottom (lo : LinearOrder (hopfLink false).Crossing)
    (so : LinearOrder (hopfLink false).State) :
    khovanovHomologyPart (hopfLink false) lo so (-2) (-6) ≠ ⊥ ∧
      ∀ j : ℤ, j < -6 → khovanovHomologyPart (hopfLink false) lo so (-2) j = ⊥ := by
  obtain ⟨h, hΩ⟩ := exists_toKob_obj_khovanovBracket (hopfLink false) lo so
  have hp := hopfLink_numPositive.2.2.1
  have hn := hopfLink_numPositive.2.2.2
  refine ⟨?_, fun j hj => ?_⟩
  · have hq : (-6 : ℤ) - (-2 + (hopfLink false).numPositive - (hopfLink false).numNegative) =
        -2 := by
      rw [hp, hn]
      norm_num
    unfold khovanovHomologyPart
    rw [hq]
    generalize (toKob 0).obj (khovanovBracket (hopfLink false) lo so) = Ω at hΩ ⊢
    subst hΩ
    exact hopfLink_map_comap_bottom false h lo so _ (-2) (by rw [hn]; norm_num)
  · unfold khovanovHomologyPart
    generalize (toKob 0).obj (khovanovBracket (hopfLink false) lo so) = Ω at hΩ ⊢
    subst hΩ
    refine hopfLink_map_comap_eq_bot false h lo so _ (-2) _ ?_
    rw [hp, hn]
    exact lt_abs.2 (Or.inr (by push_cast; omega))


/-- **The Hopf link, the sign of the degree.**  At the bottom of the cube the state in which
both loops carry `v₊`, of degree `2`, is not a cycle: the saddles merge the two loops and send
it to `v₊`.  So the group two steps above the lowest one vanishes: `H^{0,4}` for the positive
diagram and `H^{-2,-2}` for the negative one. -/
theorem khovanovHomologyPart_hopfLink_bottom_eq_bot :
    (∀ (lo : LinearOrder (hopfLink true).Crossing) (so : LinearOrder (hopfLink true).State),
      khovanovHomologyPart (hopfLink true) lo so 0 4 = ⊥) ∧
    ∀ (lo : LinearOrder (hopfLink false).Crossing) (so : LinearOrder (hopfLink false).State),
      khovanovHomologyPart (hopfLink false) lo so (-2) (-2) = ⊥ := by
  refine ⟨fun lo so => ?_, fun lo so => ?_⟩
  · obtain ⟨h, hΩ⟩ := exists_toKob_obj_khovanovBracket (hopfLink true) lo so
    have hp := hopfLink_numPositive.1
    have hn := hopfLink_numPositive.2.1
    have hq : (4 : ℤ) - (0 + (hopfLink true).numPositive - (hopfLink true).numNegative) = 2 := by
      rw [hp, hn]
      norm_num
    unfold khovanovHomologyPart
    rw [hq]
    generalize (toKob 0).obj (khovanovBracket (hopfLink true) lo so) = Ω at hΩ ⊢
    subst hΩ
    exact hopfLink_map_comap_bottom_eq_bot true h lo so _ 0 (by rw [hn]; norm_num)
  · obtain ⟨h, hΩ⟩ := exists_toKob_obj_khovanovBracket (hopfLink false) lo so
    have hp := hopfLink_numPositive.2.2.1
    have hn := hopfLink_numPositive.2.2.2
    have hq : (-2 : ℤ) - (-2 + (hopfLink false).numPositive - (hopfLink false).numNegative) =
        2 := by
      rw [hp, hn]
      norm_num
    unfold khovanovHomologyPart
    rw [hq]
    generalize (toKob 0).obj (khovanovBracket (hopfLink false) lo so) = Ω at hΩ ⊢
    subst hΩ
    exact hopfLink_map_comap_bottom_eq_bot false h lo so _ (-2) (by rw [hn]; norm_num)

end GradedHomologySanity

end BarNatan
