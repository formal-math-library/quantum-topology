/-
Chains of the complex of abelian groups of the cube of a link diagram: the states in which all
loops carry the same vector, at the top and at the bottom of the cube.
-/
import Canon.BarNatan.KhovanovHomology
import Canon.Lemmas.BarNatan.BracketCube
import Canon.Lemmas.BarNatan.CubeOperation
import Canon.Lemmas.BarNatan.Degree

/-!
# Chains of the cube of a link diagram

Khovanov's topological field theory makes a complex of abelian groups of the formal complex of
the cube of a link diagram.  Its chain group in a degree is the direct sum of the groups of the
smoothings of that degree, and the components of its differential are the homomorphisms of the
signed edge cobordisms.  Since the field theory respects the degrees, two chains are easy to
control:

* `BarNatan.exists_chain_notMem_range_d`: the chain whose components are the states in which
  every loop carries `v₊` is not a boundary, when no edge cobordism into its degree can reach
  the degree of these states;
* `BarNatan.exists_chain_d_eq_zero`: the chain whose components are the states in which every
  loop carries `v₋` is a cycle, when no edge cobordism out of its degree can reach below the
  degree of these states;
* `BarNatan.eq_zero_of_d_eq_zero_of_forall_π_mem_part`: in a layer with a single state, a
  nonzero multiple of the state in which every loop carries `v₊` is not a cycle, when an edge
  cobordism takes it to a state in which every loop carries `v₊`.

The file also records that a class of the homology of a complex of abelian groups vanishes only
for boundaries.
-/

open CategoryTheory

namespace BarNatan

/-- A sum of homomorphisms of abelian groups is evaluated term by term. -/
theorem hom_sum_apply {M N : ModuleCat.{0} ℤ} {ι : Type} (s : Finset ι) (f : ι → (M ⟶ N))
    (x : M) : (∑ a ∈ s, f a).hom x = ∑ a ∈ s, (f a).hom x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ModuleCat.hom_add, LinearMap.add_apply, ih]

/-- A class of the homology of a complex of abelian groups vanishes only for the cycles that are
boundaries. -/
theorem exists_d_eq_of_homologyπ_eq_zero (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (j i : ℤ)
    (hji : j + 1 = i) (c : K.cycles i) (hc : (K.homologyπ i).hom c = 0) :
    ∃ y : K.X j, (K.d j i).hom y = (K.iCycles i).hom c := by
  have hex : (ShortComplex.mk (K.toCycles j i) (K.homologyπ i)
      (K.toCycles_comp_homologyπ j i)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel j i (by simp [← hji]))
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex c hc
  refine ⟨y, ?_⟩
  have h1 : (K.d j i).hom y = (K.iCycles i).hom ((K.toCycles j i).hom y) := by
    rw [← K.toCycles_i j i]
    rfl
  rw [h1]
  exact congrArg _ hy

/-- The components of the image of a chain under the homomorphism that Khovanov's topological
field theory makes of a morphism of formal direct sums: the component in a summand is the sum
of the images of the components of the chain under the homomorphisms of the matrix entries. -/
theorem π_lift_map {M N : Mat_ (Cob3l 0)} (f : M ⟶ N)
    (x : (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).obj M) (b : N.ι) :
    (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (N.X p)) b).hom
        (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map f).hom x) =
      ∑ a : M.ι, ((khovanovTQFT ⋙ GradedModuleCatB.forget).map (f a b)).hom
        ((Limits.biproduct.π
          (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (M.X p)) a).hom x) := by
  have h : (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map f ≫ Limits.biproduct.π
      (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (N.X p)) b =
      ∑ a : M.ι, Limits.biproduct.π
        (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj (M.X p)) a ≫
          (khovanovTQFT ⋙ GradedModuleCatB.forget).map (f a b) := by
    change Limits.biproduct.matrix
      (fun a b => (khovanovTQFT ⋙ GradedModuleCatB.forget).map (f a b)) ≫ _ = _
    rw [Limits.biproduct.matrix_π, Limits.biproduct.desc_eq]
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x
  exact h2.trans (hom_sum_apply _ _ x)

/-- An element of a finite direct sum of abelian groups all of whose components vanish is
zero. -/
theorem eq_zero_of_π_eq_zero {J : Type} [Fintype J] (f : J → ModuleCat.{0} ℤ)
    (w : (⨁ f : ModuleCat.{0} ℤ)) (hw : ∀ b, (Limits.biproduct.π f b).hom w = 0) :
    w = 0 := by
  classical
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Limits.biproduct.total (f := f))) w
  rw [hom_sum_apply] at h
  refine h.symm.trans (Finset.sum_eq_zero fun b _ => ?_)
  change (Limits.biproduct.ι f b).hom ((Limits.biproduct.π f b).hom w) = 0
  rw [hw b, map_zero]

/-- The element of a finite direct sum of abelian groups with prescribed components. -/
theorem exists_π_eq {J : Type} [Fintype J] (f : J → ModuleCat.{0} ℤ) (v : ∀ b, f b) :
    ∃ z : (⨁ f : ModuleCat.{0} ℤ), ∀ b, (Limits.biproduct.π f b).hom z = v b := by
  refine ⟨(Limits.biproduct.lift fun b => ModuleCat.ofHom
    (LinearMap.toSpanSingleton ℤ (f b) (v b))).hom (1 : ℤ), fun b => ?_⟩
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Limits.biproduct.lift_π
    (fun b => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (f b) (v b))) b)) (1 : ℤ)
  refine h.trans ?_
  rw [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply]
  exact @one_smul ℤ _ _ (f b).isModule.toDistribMulAction.toMulAction (v b)

/-- The degree of a state is at most the number of loops. -/
theorem Smoothing.stateDegree_le (O : Smoothing 0) (S : Finset O.Loop) :
    O.stateDegree S ≤ Fintype.card O.Loop := by
  unfold Smoothing.stateDegree
  omega

/-- The degree of a state is at least minus the number of loops. -/
theorem Smoothing.neg_le_stateDegree (O : Smoothing 0) (S : Finset O.Loop) :
    -(Fintype.card O.Loop : ℤ) ≤ O.stateDegree S := by
  unfold Smoothing.stateDegree
  have := Finset.card_le_univ S
  omega

/-- An element of the group of a smoothing lies in the part of degree `j` exactly when it is a
combination of states of degree `j`. -/
theorem mem_part_khovanovTQFT_iff (O : Smoothing 0) (j : ℤ) (v : Finset O.Loop → ℤ) :
    v ∈ (khovanovTQFT.obj (Cob3l.of O)).part j ↔ ∀ S, v S ≠ 0 → O.stateDegree S = j :=
  Iff.rfl

variable (T : OrientedTangleDiagram []) (h : IsCommCube T.cubeEdgeMap)
  (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)

/-- The components of the differential of the complex of abelian groups of the cube of a link
diagram: the component of a boundary at a state is the sum, over the states one step lower, of
the images of the components of the chain under the homomorphisms of the signed edge maps. -/
theorem π_cubeComplex_d (shift j : ℤ)
    (x : (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).X j)
    (b : Fin (cubeLayer T.Crossing shift (j + 1)).card) :
    (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift (j + 1) p)))) b).hom
      (((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).d j (j + 1)).hom
          x) =
    ∑ a : Fin (cubeLayer T.Crossing shift j).card,
      ((khovanovTQFT ⋙ GradedModuleCatB.forget).map (cubeEdge T.cubeEdgeMap lo
        (cubeVertex so shift j a) (cubeVertex so shift (j + 1) b))).hom
      ((Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift j p)))) a).hom x) := by
  have hd : (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).d j (j + 1) =
      (Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map
        (cubeD T.cubeEdgeMap lo so shift j) := by
    rw [Functor.mapHomologicalComplex_obj_d, cubeComplex_d]
    rfl
  rw [hd]
  exact π_lift_map (cubeD T.cubeEdgeMap lo so shift j) x b

/-- The homomorphism of a signed edge map of the cube of a link diagram, evaluated at a state of
the target: a signed sum of matrix entries of the edge cobordism, and zero where there is no
edge. -/
theorem map_cubeEdge_apply (t t' : T.State) (w : Finset (T.smoothing t).Loop → ℤ)
    (S' : Finset (T.smoothing t').Loop) :
    ((khovanovTQFT ⋙ GradedModuleCatB.forget).map (cubeEdge T.cubeEdgeMap lo t t')).hom w S' =
      if IsCubeEdge t t' then
        cubeSign lo t t' * ∑ S, w S * (T.cubeCob t t').khovanovEntry S S' else 0 := by
  by_cases he : IsCubeEdge t t'
  · rw [if_pos he, cubeEdge_eq _ _ he, Functor.map_zsmul]
    change cubeSign lo t t' * (khovanovFunctor.map (Cob3l.homMk (T.cubeCob t t'))).hom w S' = _
    rw [khovanovFunctor_map_homMk]
  · rw [if_neg he, cubeEdge_eq_zero _ _ he, Functor.map_zero]
    rfl

/-- **Nothing beyond the extreme degrees.**  If the absolute value of `q` exceeds the number of
loops of every smoothing in the layer of degree `j`, a chain of degree `j` all of whose
components are homogeneous of degree `q` vanishes. -/
theorem eq_zero_of_forall_π_mem_part (shift j q : ℤ)
    (hq : ∀ t ∈ cubeLayer T.Crossing shift j, (Fintype.card (T.smoothing t).Loop : ℤ) < |q|)
    (z : (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).X j)
    (hz : ∀ p, (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift j p)))) p).hom z ∈
      (khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so shift j p)))).part q) :
    z = 0 := by
  refine eq_zero_of_π_eq_zero _ z fun p => ?_
  funext S
  by_contra hS
  have h1 : (T.smoothing (cubeVertex so shift j p)).stateDegree S = q :=
    (mem_part_khovanovTQFT_iff _ _ _).1 (hz p) S hS
  have h2 := (T.smoothing (cubeVertex so shift j p)).stateDegree_le S
  have h3 := (T.smoothing (cubeVertex so shift j p)).neg_le_stateDegree S
  have h4 := hq _ (cubeVertex_mem so shift j p)
  rw [← h1] at h4
  exact absurd (abs_le.2 ⟨h3, h2⟩) (not_le.2 h4)

/-- **The top states.**  Suppose that all smoothings in the layer of degree `j + 1` have `N`
loops, and that no edge cobordism into this layer can reach the degree `N`: the number of loops
of its source plus its degree is less than `N`.  Then the chain whose components are the states
in which every loop carries `v₊` is homogeneous of degree `N` and is not a boundary. -/
theorem exists_chain_notMem_range_d (shift j N : ℤ)
    (hne : (cubeLayer T.Crossing shift (j + 1)).Nonempty)
    (hN : ∀ t ∈ cubeLayer T.Crossing shift (j + 1),
      (Fintype.card (T.smoothing t).Loop : ℤ) = N)
    (hdeg : ∀ t, ∀ t' ∈ cubeLayer T.Crossing shift (j + 1), IsCubeEdge t t' →
      (Fintype.card (T.smoothing t).Loop : ℤ) + (T.cubeCob t t').degree < N) :
    ∃ z : (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).X (j + 1),
      (∀ p, (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of (T.smoothing (cubeVertex so shift (j + 1) p)))) p).hom z ∈
        (khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so shift (j + 1) p)))).part N) ∧
      z ∉ LinearMap.range ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)
        ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (cubeComplex T.cubeEdgeMap h lo so shift)).d j (j + 1)).hom := by
  classical
  obtain ⟨z, hz⟩ := exists_π_eq (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
    (Cob3l.of (T.smoothing (cubeVertex so shift (j + 1) p))))
    (fun p => (Pi.single ∅ 1 : Finset (T.smoothing (cubeVertex so shift (j + 1) p)).Loop → ℤ))
  refine ⟨z, fun p => ?_, ?_⟩
  · rw [hz p]
    refine (mem_part_khovanovTQFT_iff _ _ _).2 fun S hS => ?_
    have hS' : S = ∅ := by
      by_contra hne'
      exact hS (Pi.single_eq_of_ne hne' _)
    rw [hS']
    have := hN _ (cubeVertex_mem so shift (j + 1) p)
    unfold Smoothing.stateDegree
    rw [Finset.card_empty]
    omega
  · rintro ⟨y, hy⟩
    let b : Fin (cubeLayer T.Crossing shift (j + 1)).card := ⟨0, Finset.card_pos.2 hne⟩
    have h1 := congrArg (fun w => (Limits.biproduct.π (fun p =>
      (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift (j + 1) p)))) b).hom w) hy
    beta_reduce at h1
    rw [π_cubeComplex_d, hz b] at h1
    have hzero : ∀ (a : Fin (cubeLayer T.Crossing shift j).card)
        (w : Finset (T.smoothing (cubeVertex so shift j a)).Loop → ℤ),
        ((khovanovTQFT ⋙ GradedModuleCatB.forget).map (cubeEdge T.cubeEdgeMap lo
          (cubeVertex so shift j a) (cubeVertex so shift (j + 1) b))).hom w ∅ = 0 := by
      intro a w
      refine (map_cubeEdge_apply T lo _ _ w ∅).trans ?_
      split_ifs with he
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun S _ => mul_eq_zero_of_right _ ?_)
        by_contra hent
        have h3 := (T.cubeCob (cubeVertex so shift j a)
          (cubeVertex so shift (j + 1) b)).stateDegree_eq_of_khovanovEntry_ne_zero hent
        have h4 := (T.smoothing (cubeVertex so shift j a)).stateDegree_le S
        have h5 := hdeg _ _ (cubeVertex_mem so shift (j + 1) b) he
        have h6 := hN _ (cubeVertex_mem so shift (j + 1) b)
        unfold Smoothing.stateDegree at h3
        rw [Finset.card_empty] at h3
        omega
      · rfl
    let ev : ((khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift (j + 1) b)))) →ₗ[ℤ] ℤ :=
      (LinearMap.proj ∅ :
        (Finset (T.smoothing (cubeVertex so shift (j + 1) b)).Loop → ℤ) →ₗ[ℤ] ℤ)
    have h2 := congrArg ev h1
    rw [map_sum] at h2
    have hev : ∀ w : Finset (T.smoothing (cubeVertex so shift (j + 1) b)).Loop → ℤ,
        ev w = w ∅ := fun _ => rfl
    exact absurd ((Finset.sum_eq_zero fun a _ => hzero a _).symm.trans
      (h2.trans ((hev _).trans (Pi.single_eq_same ∅ 1)))) zero_ne_one

/-- **The bottom states.**  Suppose that all smoothings in the layer of degree `j` have `N`
loops, and that no edge cobordism out of this layer can reach the degree `-N - 1`: the number
of loops of its target plus its degree is less than `N`.  Then the chain whose components are
the states in which every loop carries `v₋` is nonzero, homogeneous of degree `-N`, and a
cycle. -/
theorem exists_chain_d_eq_zero (shift j N : ℤ)
    (hne : (cubeLayer T.Crossing shift j).Nonempty)
    (hN : ∀ t ∈ cubeLayer T.Crossing shift j, (Fintype.card (T.smoothing t).Loop : ℤ) = N)
    (hdeg : ∀ t ∈ cubeLayer T.Crossing shift j, ∀ t', IsCubeEdge t t' →
      (Fintype.card (T.smoothing t').Loop : ℤ) + (T.cubeCob t t').degree < N) :
    ∃ z : (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).X j,
      z ≠ 0 ∧
      (∀ p, (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
          (Cob3l.of (T.smoothing (cubeVertex so shift j p)))) p).hom z ∈
        (khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so shift j p)))).part (-N)) ∧
      ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).d j (j + 1)).hom
          z = 0 := by
  classical
  obtain ⟨z, hz⟩ := exists_π_eq (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
    (Cob3l.of (T.smoothing (cubeVertex so shift j p))))
    (fun p => (Pi.single Finset.univ 1 :
      Finset (T.smoothing (cubeVertex so shift j p)).Loop → ℤ))
  refine ⟨z, ?_, fun p => ?_, ?_⟩
  · intro hz0
    let a : Fin (cubeLayer T.Crossing shift j).card := ⟨0, Finset.card_pos.2 hne⟩
    have h1 : (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift j p)))) a).hom z = 0 := by
      rw [hz0]
      exact map_zero _
    exact zero_ne_one ((congrFun h1 Finset.univ).symm.trans
      ((congrFun (hz a) Finset.univ).trans (Pi.single_eq_same Finset.univ 1)))
  · rw [hz p]
    refine (mem_part_khovanovTQFT_iff _ _ _).2 fun S hS => ?_
    have hS' : S = Finset.univ := by
      by_contra hne'
      exact hS (Pi.single_eq_of_ne hne' _)
    rw [hS']
    have := hN _ (cubeVertex_mem so shift j p)
    unfold Smoothing.stateDegree
    rw [Finset.card_univ]
    omega
  · refine eq_zero_of_π_eq_zero (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
      (Cob3l.of (T.smoothing (cubeVertex so shift (j + 1) p)))) _ fun b => ?_
    refine (π_cubeComplex_d T h lo so shift j z b).trans (Finset.sum_eq_zero fun a _ => ?_)
    refine (congrArg (fun w => ((khovanovTQFT ⋙ GradedModuleCatB.forget).map
      (cubeEdge T.cubeEdgeMap lo (cubeVertex so shift j a)
        (cubeVertex so shift (j + 1) b))).hom w) (hz a)).trans ?_
    funext S'
    refine (map_cubeEdge_apply T lo _ _ _ S').trans ?_
    split_ifs with he
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun S _ => ?_)
      by_cases hS : S = Finset.univ
      · refine mul_eq_zero_of_right _ ?_
        by_contra hent
        rw [hS] at hent
        have h3 := (T.cubeCob (cubeVertex so shift j a)
          (cubeVertex so shift (j + 1) b)).stateDegree_eq_of_khovanovEntry_ne_zero hent
        have h4 := (T.smoothing (cubeVertex so shift (j + 1) b)).neg_le_stateDegree S'
        have h5 := hdeg _ (cubeVertex_mem so shift j a) _ he
        have h6 := hN _ (cubeVertex_mem so shift j a)
        unfold Smoothing.stateDegree at h3 h4
        rw [Finset.card_univ] at h3
        omega
      · exact mul_eq_zero_of_left (Pi.single_eq_of_ne hS _) _
    · rfl

/-- Above the top of the cube the differential of the complex of abelian groups of the cube of
a link diagram vanishes. -/
theorem cubeComplex_d_eq_zero_of_tgt (shift i j : ℤ)
    (hj : j < -shift ∨ (Fintype.card T.Crossing : ℤ) - shift < j) :
    (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).d i j = 0 :=
  Limits.IsZero.eq_of_tgt ((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map_isZero
    (isZero_cubeComplex_X T.cubeEdgeMap h lo so shift j hj)) _ _

/-- Below the bottom of the cube the differential of the complex of abelian groups of the cube
of a link diagram vanishes. -/
theorem cubeComplex_d_eq_zero_of_src (shift i j : ℤ)
    (hi : i < -shift ∨ (Fintype.card T.Crossing : ℤ) - shift < i) :
    (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).d i j = 0 :=
  Limits.IsZero.eq_of_src ((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).map_isZero
    (isZero_cubeComplex_X T.cubeEdgeMap h lo so shift i hi)) _ _

/-- The classes of the cycles in a subgroup of chains without nonzero elements vanish. -/
theorem map_comap_eq_bot (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (i : ℤ)
    (P : Submodule ℤ (K.X i)) (hP : ∀ z ∈ P, z = 0) :
    (P.comap (K.iCycles i).hom).map (K.homologyπ i).hom = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨c, hc, rfl⟩
  have hc0 : (K.iCycles i).hom c = 0 := hP _ hc
  have hm : Function.Injective (K.iCycles i).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have h0 : c = 0 := hm (hc0.trans (map_zero _).symm)
  rw [h0]
  exact (Submodule.mem_bot ℤ).2 (map_zero _)

/-- **The top of a complex.**  If the differential out of degree `i` vanishes, a chain of a
subgroup of the chains of degree `i` that is not a boundary has a nonzero class: the classes of
the cycles in that subgroup do not all vanish. -/
theorem map_comap_ne_bot_of_notMem_range (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (j i : ℤ)
    (hji : j + 1 = i) (hd : K.d i (i + 1) = 0) (P : Submodule ℤ (K.X i)) (z : K.X i)
    (hz : z ∈ P) (hr : z ∉ LinearMap.range (K.d j i).hom) :
    (P.comap (K.iCycles i).hom).map (K.homologyπ i).hom ≠ ⊥ := by
  let e₁ := K.iCyclesIso i (i + 1) (by simp) hd
  have k₂ : (K.iCycles i).hom (e₁.inv z) = z := show e₁.hom (e₁.inv z) = z by simp
  intro hbot
  have hmem : (K.homologyπ i).hom (e₁.inv z) ∈
      (P.comap (K.iCycles i).hom).map (K.homologyπ i).hom :=
    Submodule.mem_map.2 ⟨e₁.inv z, Submodule.mem_comap.2 (by rw [k₂]; exact hz), rfl⟩
  rw [hbot] at hmem
  obtain ⟨y, hy⟩ :=
    exists_d_eq_of_homologyπ_eq_zero K j i hji _ ((Submodule.mem_bot ℤ).1 hmem)
  exact hr ⟨y, hy.trans k₂⟩

/-- **The bottom of a complex.**  If the differential into degree `i` vanishes, a nonzero cycle
of a subgroup of the chains of degree `i` has a nonzero class: the classes of the cycles in
that subgroup do not all vanish. -/
theorem map_comap_ne_bot_of_d_eq_zero (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (j i : ℤ)
    (hji : j + 1 = i) (hd' : K.d j i = 0) (P : Submodule ℤ (K.X i)) (z : K.X i) (hz : z ∈ P)
    (hz0 : z ≠ 0) (hd : (K.d i (i + 1)).hom z = 0) :
    (P.comap (K.iCycles i).hom).map (K.homologyπ i).hom ≠ ⊥ := by
  have hex : (ShortComplex.mk (K.iCycles i) (K.d i (i + 1)) (K.iCycles_d i (i + 1))).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel i (i + 1) (by simp))
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex z hd
  have hc' : (K.iCycles i).hom c = z := hc
  intro hbot
  have hmem : (K.homologyπ i).hom c ∈ (P.comap (K.iCycles i).hom).map (K.homologyπ i).hom :=
    Submodule.mem_map.2 ⟨c, Submodule.mem_comap.2 (by rw [hc']; exact hz), rfl⟩
  rw [hbot] at hmem
  obtain ⟨y, hy⟩ :=
    exists_d_eq_of_homologyπ_eq_zero K j i hji _ ((Submodule.mem_bot ℤ).1 hmem)
  rw [hd', hc'] at hy
  exact hz0 hy.symm

/-- **The highest states of a one-point layer are not cycles.**  Suppose that the layer of
degree `j` of the cube is the single state `s`, whose smoothing has `N` loops, and that some
edge cobordism out of `s` has a nonzero matrix entry from the state in which every loop carries
`v₊` to the state in which every loop carries `v₊`.  Then a cycle of degree `j` whose components
are homogeneous of degree `N` vanishes. -/
theorem eq_zero_of_d_eq_zero_of_forall_π_mem_part (shift j : ℤ) (s t : T.State)
    (hs : ∀ u ∈ cubeLayer T.Crossing shift j, u = s) (he : IsCubeEdge s t)
    (hent : (T.cubeCob s t).khovanovEntry ∅ ∅ ≠ 0)
    (z : (((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).X j)
    (hz : ∀ p, (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift j p)))) p).hom z ∈
      (khovanovTQFT.obj (Cob3l.of (T.smoothing (cubeVertex so shift j p)))).part
        (Fintype.card (T.smoothing s).Loop))
    (hd : ((((Mat_.lift (khovanovTQFT ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (cubeComplex T.cubeEdgeMap h lo so shift)).d j (j + 1)).hom
        z = 0) : z = 0 := by
  classical
  refine eq_zero_of_π_eq_zero (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
    (Cob3l.of (T.smoothing (cubeVertex so shift j p)))) z fun a => ?_
  have ha : cubeVertex so shift j a = s := hs _ (cubeVertex_mem so shift j a)
  have hone : ∀ a' : Fin (cubeLayer T.Crossing shift j).card, a' = a := fun a' =>
    cubeVertex_injective so shift j ((hs _ (cubeVertex_mem so shift j a')).trans ha.symm)
  have hsupp : ∀ S : Finset (T.smoothing (cubeVertex so shift j a)).Loop, S ≠ ∅ →
      (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift j p)))) a).hom z S = 0 := by
    intro S hS
    by_contra hne
    have h1 := (mem_part_khovanovTQFT_iff _ _ _).1 (hz a) S hne
    unfold Smoothing.stateDegree at h1
    have hcard : Fintype.card (T.smoothing (cubeVertex so shift j a)).Loop =
        Fintype.card (T.smoothing s).Loop := by rw [ha]
    have h2 : S.card = 0 := by omega
    exact hS (Finset.card_eq_zero.1 h2)
  have ht : t ∈ cubeLayer T.Crossing shift (j + 1) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have hmem : s ∈ cubeLayer T.Crossing shift j := ha ▸ cubeVertex_mem so shift j a
    have h1 : (cubeHeight s : ℤ) = j + shift := (Finset.mem_filter.1 hmem).2
    rw [he.2]
    push_cast
    omega
  obtain ⟨b, hb⟩ := exists_cubeVertex_eq so shift (j + 1) t ht
  have h1 := (π_cubeComplex_d T h lo so shift j z b).symm.trans
    ((congrArg (fun w => (Limits.biproduct.π (fun p =>
      (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
        (Cob3l.of (T.smoothing (cubeVertex so shift (j + 1) p)))) b).hom w) hd).trans
      (map_zero _))
  rw [Fintype.sum_eq_single a fun a' ha' => absurd (hone a') ha'] at h1
  have h2 := congrFun h1 ∅
  have h3 := (map_cubeEdge_apply T lo _ _ _ ∅).symm.trans h2
  rw [if_pos (by rw [ha, hb]; exact he),
    Finset.sum_eq_single ∅ (fun S _ hS => mul_eq_zero_of_left (hsupp S hS) _)
      (fun hn => absurd (Finset.mem_univ _) hn)] at h3
  have hent' : (T.cubeCob (cubeVertex so shift j a)
      (cubeVertex so shift (j + 1) b)).khovanovEntry ∅ ∅ ≠ 0 := by
    rw [ha, hb]
    exact hent
  have hsign : cubeSign lo (cubeVertex so shift j a) (cubeVertex so shift (j + 1) b) ≠ 0 := by
    unfold cubeSign
    exact pow_ne_zero _ (by norm_num)
  have h4 : (Limits.biproduct.π (fun p => (khovanovTQFT ⋙ GradedModuleCatB.forget).obj
      (Cob3l.of (T.smoothing (cubeVertex so shift j p)))) a).hom z ∅ = 0 := by
    rcases mul_eq_zero.1 h3 with h5 | h5
    · exact absurd h5 hsign
    · exact (mul_eq_zero.1 h5).resolve_right hent'
  funext S
  by_cases hS : S = ∅
  · rw [hS]
    exact h4
  · exact hsupp S hS

/-- The classes of the cycles in a subgroup of chains that contains no nonzero cycle vanish. -/
theorem map_comap_eq_bot_of_d_eq_zero (K : CochainComplex (ModuleCat.{0} ℤ) ℤ) (i : ℤ)
    (P : Submodule ℤ (K.X i)) (hP : ∀ z ∈ P, (K.d i (i + 1)).hom z = 0 → z = 0) :
    (P.comap (K.iCycles i).hom).map (K.homologyπ i).hom = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨c, hc, rfl⟩
  have hd : (K.d i (i + 1)).hom ((K.iCycles i).hom c) = 0 :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.iCycles_d i (i + 1))) c
  have hc0 : (K.iCycles i).hom c = 0 := hP _ hc hd
  have hm : Function.Injective (K.iCycles i).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have h0 : c = 0 := hm (hc0.trans (map_zero _).symm)
  rw [h0]
  exact (Submodule.mem_bot ℤ).2 (map_zero _)

end BarNatan
