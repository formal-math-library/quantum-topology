/-
The entries of the morphism that a planar arc diagram induces from a morphism in its hole `0` are
those of its operation on formal complexes.
-/
import Canon.Lemmas.BarNatan.Ends.WithoutEnds

/-!
# The operation of a planar arc diagram on a chain map in one hole, by entries

Bar-Natan's planar arc diagrams operate on formal complexes and on their chain maps in the manner of
a tensor product (Section 5 of his paper), and a morphism in a small disk is read in a larger tangle
diagram as `D(Ψ, I, …, I)`, for the planar arc diagram `D` of the rest of the diagram.  This file
shows that `BarNatan.OrientedPlanarArcCode.tangleActEntry` writes this morphism by its entries.

## Main results

* `BarNatan.actComplexIso`: the complex that `D` makes of the complexes of the cubes of the pieces
  is the complex of the cube of the composite diagram.
* `BarNatan.operationMap_comp_actComplexIso_hom`: these isomorphisms are natural in the piece in the
  hole `0`.
* `BarNatan.OrientedPlanarArcCode.bracketMap_tangleActEntry_eq_complexOperationMap`: the chain map
  with the entries `tangleActEntry` is `D(Ψ, I, …, I)`.
* `BarNatan.OrientedPlanarArcCode.bracketMap_actEntry_eq_complexOperationMap`: the same for link
  diagrams and the entries `actEntry`.
-/

open CategoryTheory

namespace BarNatan

universe v u

section Reindex

variable {A : Type u} [Category.{v} A] [Preadditive A] {K L K' L' : CochainComplex (Mat_ A) ℤ}

/-- The components of an isomorphism of complexes given by bijections of the summands. -/
theorem complexIsoOfEquiv_hom_f (φ : ∀ j, (K.X j).ι ≃ (L.X j).ι)
    (u : ∀ j a, (K.X j).X a ≅ (L.X j).X (φ j a))
    (h : ∀ j a b, (K.d j (j + 1) : Mat_.Hom _ _) a b ≫ (u (j + 1) b).hom =
      (u j a).hom ≫ (L.d j (j + 1) : Mat_.Hom _ _) (φ j a) (φ (j + 1) b)) (j : ℤ) :
    (complexIsoOfEquiv φ u h).hom.f j = (matIsoOfEquiv (φ j) (u j)).hom :=
  rfl

/-- Isomorphisms of complexes given by bijections of the summands are natural for chain maps whose
entries correspond. -/
theorem comp_complexIsoOfEquiv_hom (φ : ∀ j, (K.X j).ι ≃ (L.X j).ι)
    (u : ∀ j a, (K.X j).X a ≅ (L.X j).X (φ j a))
    (h : ∀ j a b, (K.d j (j + 1) : Mat_.Hom _ _) a b ≫ (u (j + 1) b).hom =
      (u j a).hom ≫ (L.d j (j + 1) : Mat_.Hom _ _) (φ j a) (φ (j + 1) b))
    (φ' : ∀ j, (K'.X j).ι ≃ (L'.X j).ι) (u' : ∀ j a, (K'.X j).X a ≅ (L'.X j).X (φ' j a))
    (h' : ∀ j a b, (K'.d j (j + 1) : Mat_.Hom _ _) a b ≫ (u' (j + 1) b).hom =
      (u' j a).hom ≫ (L'.d j (j + 1) : Mat_.Hom _ _) (φ' j a) (φ' (j + 1) b))
    (f : K ⟶ K') (g : L ⟶ L')
    (hfg : ∀ j a b, (f.f j : Mat_.Hom _ _) a b ≫ (u' j b).hom =
      (u j a).hom ≫ (g.f j : Mat_.Hom _ _) (φ j a) (φ' j b)) :
    f ≫ (complexIsoOfEquiv φ' u' h').hom = (complexIsoOfEquiv φ u h).hom ≫ g := by
  classical
  refine HomologicalComplex.hom_ext _ _ fun j => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, complexIsoOfEquiv_hom_f,
    complexIsoOfEquiv_hom_f]
  ext a c
  obtain ⟨b, rfl⟩ := (φ' j).surjective c
  refine (Mat_.comp_apply _ _ a (φ' j b)).trans (Eq.trans ?_ (Mat_.comp_apply _ _ a (φ' j b)).symm)
  rw [Finset.sum_eq_single b, Finset.sum_eq_single (φ j a)]
  · rw [matIsoOfEquiv_hom_apply, matIsoOfEquiv_hom_apply]
    exact hfg j a b
  · intro b' _ hb'
    rw [matIsoOfEquiv_hom_apply_of_ne _ _ _ _ fun h' => hb' h'.symm, Limits.zero_comp]
  · intro h'
    exact absurd (Finset.mem_univ _) h'
  · intro b' _ hb'
    rw [matIsoOfEquiv_hom_apply_of_ne _ _ _ _ fun h' => hb' ((φ' j).injective h'),
      Limits.comp_zero]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

end Reindex

section FlatCubeHom

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {A : Type u}
  [Category.{v} A] [Preadditive A] {X : (ι → Bool) → A} {Y : (ι' → Bool) → A}
  {e : ∀ s s', X s ⟶ X s'} {e' : ∀ t t', Y t ⟶ Y t'} {he : IsCommCube e} {he' : IsCommCube e'}
  {lo : LinearOrder ι} {so : LinearOrder (ι → Bool)} {shift : ℤ} {lo' : LinearOrder ι'}
  {so' : LinearOrder (ι' → Bool)} {shift' : ℤ}

/-- The entries, between summands of the same degree, of a chain map between the complexes of two
cubes that is given by its entries between vertices. -/
theorem flatMap_apply_of_eq {f : cubeComplex e he lo so shift ⟶ cubeComplex e' he' lo' so' shift'}
    {m : ∀ s t, X s ⟶ Y t} (hf : ∀ j, f.f j = cubeMatrix m so shift j so' shift' j)
    {S S' : Finset ℤ} (y : (flatObj (cubeComplex e he lo so shift) S).ι)
    (y' : (flatObj (cubeComplex e' he' lo' so' shift') S').ι) (h : (y.1 : ℤ) = y'.1) :
    flatMap f S S' y y' =
      m (flatVertex e he lo so shift S y) (flatVertex e' he' lo' so' shift' S' y') := by
  obtain ⟨⟨p, hp⟩, a⟩ := y
  obtain ⟨⟨q, hq⟩, b⟩ := y'
  obtain rfl : p = q := h
  change homFamily f p p a b = _
  rw [homFamily_self, hf]
  rfl

/-- Between summands of different degrees, the entries of a chain map are zero. -/
theorem flatMap_apply_of_ne {K L : CochainComplex (Mat_ A) ℤ} (f : K ⟶ L) {S S' : Finset ℤ}
    (y : (flatObj K S).ι) (y' : (flatObj L S').ι) (h : (y.1 : ℤ) ≠ y'.1) :
    flatMap f S S' y y' = 0 := by
  change homFamily f y.1 y'.1 y.2 y'.2 = 0
  rw [homFamily_of_ne _ h]
  rfl

variable (e he lo so) in
/-- The complexes of a cube with equal shifts are isomorphic. -/
noncomputable def cubeComplexCast {p q : ℤ} (h : q = p) :
    cubeComplex e he lo so q ≅ cubeComplex e he lo so p :=
  eqToIso (congrArg (cubeComplex e he lo so) h)

/-- A chain map between the complexes of two cubes has the same entries when the shifts are
replaced by equal ones. -/
theorem cubeComplexCast_comp_f {p q p' q' : ℤ} (h : q = p) (h' : q' = p')
    {f : cubeComplex e he lo so p ⟶ cubeComplex e' he' lo' so' p'} {m : ∀ s t, X s ⟶ Y t}
    (hf : ∀ j, f.f j = cubeMatrix m so p j so' p' j) (j : ℤ) :
    ((cubeComplexCast e he lo so h).hom ≫ f ≫ (cubeComplexCast e' he' lo' so' h').inv).f j =
      cubeMatrix m so q j so' q' j := by
  subst h h'
  rw [cubeComplexCast, cubeComplexCast, eqToIso_refl, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
    Category.id_comp, Category.comp_id, hf]

end FlatCubeHom

/-- Three squares side by side, the last vertical map of which is invertible on one side. -/
theorem comp_eq_comp_of_three_squares {A : Type u} [Category.{v} A] {K K' L L' M M' N N' : A}
    {a : K ⟶ K'} {b : L ⟶ L'} {c : N ⟶ N'} {i : K ⟶ L} {i' : K' ⟶ L'} {j : L ⟶ M} {j' : L' ⟶ M'}
    {k : M ⟶ N}
    {k' : M' ⟶ N'} {l : N' ⟶ M'} (h₁ : a ≫ i' = i ≫ b) (h₂ : b ≫ j' = j ≫ k ≫ c ≫ l)
    (h₃ : l ≫ k' = 𝟙 N') : a ≫ i' ≫ j' ≫ k' = (i ≫ j ≫ k) ≫ c := by
  rw [← Category.assoc, h₁, Category.assoc, ← Category.assoc b, h₂]
  simp only [Category.assoc, h₃, Category.comp_id]

section Degrees

variable {ι : Type} [Fintype ι] [LinearOrder ι] {C : ι → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, Preadditive (C i)] {C' : Type u} [Category.{v} C'] [Preadditive C'] {F : (∀ i, C i) ⥤ C'}

/-- The identifications of the complexes built from two choices of sets of degrees are natural. -/
theorem operationMap_comp_operationComplexIso_hom (hF : IsSlotAdditive F)
    {Ω Ω' : ∀ i, CochainComplex (Mat_ (C i)) ℤ} (f : ∀ i, Ω i ⟶ Ω' i) {S₀ S S₀' S' : ι → Finset ℤ}
    (h₀ : ∀ i q, q ∉ S₀ i → Limits.IsZero ((Ω i).X q))
    (h : ∀ i q, q ∉ S i → Limits.IsZero ((Ω i).X q))
    (h₀' : ∀ i q, q ∉ S₀' i → Limits.IsZero ((Ω' i).X q))
    (h' : ∀ i q, q ∉ S' i → Limits.IsZero ((Ω' i).X q)) :
    operationMap hF f S₀ S₀' h₀ h₀' ≫ (operationComplexIso hF Ω' S₀' S' h₀' h').hom =
      (operationComplexIso hF Ω S₀ S h₀ h).hom ≫ operationMap hF f S S' h h' := by
  refine (operationMap_comp hF f (fun i => 𝟙 (Ω' i)) S₀ S₀' S' h₀ h₀' h').trans (Eq.trans ?_
    (operationMap_comp hF (fun i => 𝟙 (Ω i)) f S₀ S S' h₀ h h').symm)
  exact congrArg (fun f => operationMap hF f S₀ S' h₀ h') (funext fun i =>
    (Category.comp_id (f i)).trans (Category.id_comp (f i)).symm)

end Degrees

section Composite

variable {d k : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
  (P : ∀ i, TangleDiagram (ks i))
  (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃ D.SubstLoop fun i => (P i).arcs)
  (hP : ∀ i, IsCommCube (P i).cubeEdgeMap) (so : ∀ i, LinearOrder (P i).State) (n : Fin d → ℤ)
  (S : Fin d → Finset ℤ)

/-- The formal complexes of the cubes of the pieces. -/
noncomputable abbrev actPieceComplex (i : Fin d) : CochainComplex (Mat_ (Cob3l (ks i))) ℤ :=
  cubeComplex (P i).cubeEdgeMap (hP i) inferInstance (so i) (n i)

/-- The states of the pieces at which a family of summands of their complexes sits. -/
noncomputable def actPieceVertex (x : ∀ i, (flatObj (actPieceComplex P hP so n i) (S i)).ι)
    (i : Fin d) : (P i).State :=
  flatVertex (P i).cubeEdgeMap (hP i) inferInstance (so i) (n i) (S i) (x i)

variable {S} in
/-- The state of the composite diagram of a family of summands of total degree `j` has height `j`
plus the sum of the shifts. -/
theorem joinPartState_actPieceVertex_mem (j : ℤ)
    (x : {x : ∀ i, (flatObj (actPieceComplex P hP so n i) (S i)).ι // ∑ i, ((x i).1 : ℤ) = j}) :
    D.joinPartState hD P (actPieceVertex P hP so n S x.1) ∈
      cubeLayer (D.wireAct hD P).Crossing (∑ i, n i) j := by
  have h : cubeHeight (D.joinPartState hD P (actPieceVertex P hP so n S x.1)) =
      ∑ i, cubeHeight (actPieceVertex P hP so n S x.1 i) :=
    (cubeHeight_cubeReindex _ _).trans (cubeHeight_cubeJoin _)
  rw [mem_cubeLayer_iff]
  refine (congrArg (Nat.cast (R := ℤ)) h).trans ?_
  have h' : ∀ i, (cubeHeight (actPieceVertex P hP so n S x.1 i) : ℤ) = ((x.1 i).1 : ℤ) + n i :=
    fun i => cubeHeight_flatVertex (P i).cubeEdgeMap (hP i) inferInstance (so i) (n i) (S i) (x.1 i)
  rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ => h' i, Finset.sum_add_distrib]
  exact congrArg (· + ∑ i, n i) x.2

variable (soA : LinearOrder (D.wireAct hD P).State)

/-- The position of the state of the composite diagram of a family of summands in the listing of its
layer. -/
noncomputable def actPieceIndex (j : ℤ)
    (x : {x : ∀ i, (flatObj (actPieceComplex P hP so n i) (S i)).ι // ∑ i, ((x i).1 : ℤ) = j}) :
    Fin (cubeLayer (D.wireAct hD P).Crossing (∑ i, n i) j).card :=
  (exists_cubeVertex_eq soA (∑ i, n i) j _
    (joinPartState_actPieceVertex_mem D hD P hP so n j x)).choose

/-- The state at this position. -/
theorem cubeVertex_actPieceIndex (j : ℤ)
    (x : {x : ∀ i, (flatObj (actPieceComplex P hP so n i) (S i)).ι // ∑ i, ((x i).1 : ℤ) = j}) :
    cubeVertex soA (∑ i, n i) j (actPieceIndex D hD P hP so n S soA j x) =
      D.joinPartState hD P (actPieceVertex P hP so n S x.1) :=
  (exists_cubeVertex_eq soA (∑ i, n i) j _
    (joinPartState_actPieceVertex_mem D hD P hP so n j x)).choose_spec

/-- The states of the pieces in the state at this position. -/
theorem partState_cubeVertex_actPieceIndex (j : ℤ)
    (x : {x : ∀ i, (flatObj (actPieceComplex P hP so n i) (S i)).ι // ∑ i, ((x i).1 : ℤ) = j}) :
    D.partState P (hD := hD)
        (cubeVertex soA (∑ i, n i) j (actPieceIndex D hD P hP so n S soA j x)) =
      actPieceVertex P hP so n S x.1 := by
  rw [cubeVertex_actPieceIndex, D.partState_joinPartState]

/-- The families of summands of total degree `j` correspond to the states of the composite diagram
in degree `j`. -/
theorem actPieceIndex_bijective (hS : ∀ i (t : (P i).State), (cubeHeight t : ℤ) - n i ∈ S i)
    (j : ℤ) :
    Function.Bijective (actPieceIndex D hD P hP so n S soA j) := by
  constructor
  · intro x x' h
    have h1 := partState_cubeVertex_actPieceIndex D hD P hP so n S soA j x
    rw [h, partState_cubeVertex_actPieceIndex] at h1
    exact Subtype.ext (funext fun i => flatVertex_injective (P i).cubeEdgeMap (hP i) inferInstance
      (so i) (n i) (S i) (congrFun h1 i).symm)
  · intro a
    set s := cubeVertex soA (∑ i, n i) j a with hs
    have hy : ∀ i, ∃ y, flatVertex (P i).cubeEdgeMap (hP i) inferInstance (so i) (n i) (S i) y =
        D.partState P s i := fun i =>
      exists_flatVertex_eq (P i).cubeEdgeMap (hP i) inferInstance (so i) (n i) (S i) (hS i) _
    choose y hy using hy
    have hsum : ∑ i, ((y i).1 : ℤ) = j := by
      have h1 := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem soA (∑ i, n i) j a)
      rw [← hs, D.cubeHeight_eq_sum_partState hD P, Nat.cast_sum] at h1
      have h2 : ∀ i, ((y i).1 : ℤ) = (cubeHeight (D.partState P s i) : ℤ) - n i := fun i => by
        rw [← hy i, cubeHeight_flatVertex]
        exact eq_sub_iff_add_eq.2 rfl
      rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_sub_distrib, h1]
      exact add_sub_cancel_right _ _
    refine ⟨⟨y, hsum⟩, cubeVertex_injective soA (∑ i, n i) j ?_⟩
    rw [cubeVertex_actPieceIndex, ← hs, ← D.joinPartState_partState hD P s]
    exact congrArg _ (funext hy)

/-- The smoothing that `D` composes from the smoothings of the pieces is isomorphic to the smoothing
of the composite diagram: the product cobordisms between the same curves. -/
noncomputable def actComposedIso (a : (D.wireAct hD P).State) :
    operationCubeObj (D.coblOp hD) (fun i (u : (P i).State) => Cob3l.of ((P i).smoothing u))
        (cubeJoin (D.partState P a)) ≅
      Cob3l.of ((D.wireAct hD P).smoothing a) :=
  (D.sameClosedCurveIso hD P ν a).symm

/-- These isomorphisms carry the signed maps along the edges of the cube of the composed smoothings
to those of the cube of the composite diagram. -/
theorem cubeEdge_comp_actComposedIso_hom (a a' : (D.wireAct hD P).State) :
    cubeEdge (operationCubeEdge (D.coblOp hD) fun i => (P i).cubeEdgeMap) (D.partOrder hD P)
        (cubeJoin (D.partState P a)) (cubeJoin (D.partState P a')) ≫
          (actComposedIso D hD P ν a').hom =
      (actComposedIso D hD P ν a).hom ≫
        cubeEdge (D.wireAct hD P).cubeEdgeMap inferInstance a a' := by
  by_cases hE : IsCubeEdge a a'
  · rw [cubeEdge_eq _ _ hE, cubeEdge_eq _ _ ((D.isCubeEdge_iff_partState hD P a a').1 hE),
      D.cubeSign_eq_partState hD P a a', Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    exact congrArg _ (D.sameClosedCurveIso_inv_comp_cubeEdgeMap hD P ν a a').symm
  · rw [cubeEdge_eq_zero _ _ hE,
      cubeEdge_eq_zero _ _ fun h => hE ((D.isCubeEdge_iff_partState hD P a a').2 h),
      Limits.zero_comp, Limits.comp_zero]

/-- The smoothing that `D` composes from the smoothings of the pieces in given states is isomorphic
to the smoothing of the composite diagram in the state with these pieces. -/
noncomputable def actSmoothingIso {t : ∀ i, (P i).State} {a : (D.wireAct hD P).State}
    (h : D.partState P a = t) :
    operationCubeObj (D.coblOp hD) (fun i (u : (P i).State) => Cob3l.of ((P i).smoothing u))
        (cubeJoin t) ≅
      Cob3l.of ((D.wireAct hD P).smoothing a) :=
  eqToIso (congrArg (fun t => operationCubeObj (D.coblOp hD)
      (fun i (u : (P i).State) => Cob3l.of ((P i).smoothing u)) (cubeJoin t)) h.symm) ≪≫
    actComposedIso D hD P ν a

/-- A morphism that agrees up to signs with a signed edge map of the cube of the composed smoothings
corresponds to a signed edge map of the cube of the composite diagram. -/
theorem comp_smul_actSmoothingIso_hom {t t' : ∀ i, (P i).State} {a a' : (D.wireAct hD P).State}
    (h : D.partState P a = t) (h' : D.partState P a' = t') (ε ε' : ℤˣ)
    (m : operationCubeObj (D.coblOp hD) (fun i (u : (P i).State) => Cob3l.of ((P i).smoothing u))
        (cubeJoin t) ⟶
      operationCubeObj (D.coblOp hD) (fun i (u : (P i).State) => Cob3l.of ((P i).smoothing u))
        (cubeJoin t'))
    (hm : (ε' : ℤ) • m = (ε : ℤ) • cubeEdge (operationCubeEdge (D.coblOp hD)
      fun i => (P i).cubeEdgeMap) (D.partOrder hD P) (cubeJoin t) (cubeJoin t')) :
    m ≫ (ε' • actSmoothingIso D hD P ν h').hom =
      (ε • actSmoothingIso D hD P ν h).hom ≫
        cubeEdge (D.wireAct hD P).cubeEdgeMap inferInstance a a' := by
  subst h h'
  simp only [Preadditive.smul_iso_hom, Units.smul_def, actSmoothingIso, eqToIso_refl,
    Iso.refl_trans, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  rw [← cubeEdge_comp_actComposedIso_hom, ← Preadditive.zsmul_comp, ← Preadditive.zsmul_comp, hm]

variable {S} in
/-- The entries of the differential of the complex that `D` makes of the complexes of the cubes of
the pieces, up to signs. -/
theorem smul_operationComplex_d (hdiag : ∀ i (u : (P i).State), (P i).cubeEdgeMap u u = 𝟙 _) (j : ℤ)
    (x : {x : ∀ i, (flatObj (actPieceComplex P hP so n i) (S i)).ι // ∑ i, ((x i).1 : ℤ) = j})
    (y : {x : ∀ i, (flatObj (actPieceComplex P hP so n i) (S i)).ι // ∑ i, ((x i).1 : ℤ) = j + 1}) :
    ((cubeJoinSign n (actPieceVertex P hP so n S y.1) : ℤˣ) : ℤ) •
        (((operationComplex (D.coblOp hD) (actPieceComplex P hP so n) S).d j (j + 1) : Mat_.Hom _ _)
            x y :
          operationCubeObj (D.coblOp hD) (fun i (u : (P i).State) => Cob3l.of ((P i).smoothing u))
              (cubeJoin (actPieceVertex P hP so n S x.1)) ⟶
            operationCubeObj (D.coblOp hD) (fun i (u : (P i).State) => Cob3l.of ((P i).smoothing u))
              (cubeJoin (actPieceVertex P hP so n S y.1))) =
      ((cubeJoinSign n (actPieceVertex P hP so n S x.1) : ℤˣ) : ℤ) •
        cubeEdge (operationCubeEdge (D.coblOp hD) fun i => (P i).cubeEdgeMap) (D.partOrder hD P)
          (cubeJoin (actPieceVertex P hP so n S x.1))
          (cubeJoin (actPieceVertex P hP so n S y.1)) := by
  have hF := D.isSlotAdditive_coblOp hD
  have hK : ((operationComplex (D.coblOp hD) (actPieceComplex P hP so n) S).d j (j + 1) :
      Mat_.Hom _ _) x y = operationEntry (D.coblOp hD) (actPieceComplex P hP so n) S x.1 y.1 :=
    (congrFun (congrFun (operationComplex_d hF _ S j (j + 1) rfl) x) y).trans
      (totalD_apply hF _ S x.1 y.1)
  refine (congrArg _ (hK.trans (operationEntry_cubeComplexFamily (fun i => (P i).cubeEdgeMap) hP
    (fun _ => inferInstance) so n S (D.coblOp hD) x.1 y.1))).trans ?_
  exact cubeJoinSign_smul_sum hF (fun i => (P i).cubeEdgeMap) hdiag (D.partOrder hD P)
    (fun _ => inferInstance)
    (fun i i' c c' h => show D.actCrossingEquiv hD P ⟨i, c⟩ < D.actCrossingEquiv hD P ⟨i', c'⟩ from
      finSigmaFinEquiv_lt_of_fst_lt (n := fun i => (P i).numCrossings) i i' c c' h)
    (fun i c c' =>
      show D.actCrossingEquiv hD P ⟨i, c⟩ < D.actCrossingEquiv hD P ⟨i, c'⟩ ↔ c < c' from
      (show StrictMono fun c : Fin (P i).numCrossings =>
          finSigmaFinEquiv (⟨i, c⟩ : Σ i, Fin (P i).numCrossings) from
        fun c c' h => finSigmaFinEquiv_lt_of_snd_lt (n := fun i => (P i).numCrossings)
          i c c' h).lt_iff_lt) n _ _

variable (hA : IsCommCube (D.wireAct hD P).cubeEdgeMap)
  (hS : ∀ i (t : (P i).State), (cubeHeight t : ℤ) - n i ∈ S i)
  (hdiag : ∀ i (u : (P i).State), (P i).cubeEdgeMap u u = 𝟙 _)

/-- The complex that `D` makes of the complexes of the cubes of the pieces is isomorphic to the
complex of the cube of the composite diagram: the summand of a family of states of the pieces is
matched with the summand of the state assembled from them, by the product cobordism between the same
curves and the sign `cubeJoinSign`. -/
noncomputable def actComplexIso :
    operationComplex (D.coblOp hD) (actPieceComplex P hP so n) S ≅
      cubeComplex (D.wireAct hD P).cubeEdgeMap hA inferInstance soA (∑ i, n i) :=
  complexIsoOfEquiv
    (fun j => Equiv.ofBijective (actPieceIndex D hD P hP so n S soA j)
      (actPieceIndex_bijective D hD P hP so n S soA hS j))
    (fun j x => cubeJoinSign n (actPieceVertex P hP so n S x.1) •
      actSmoothingIso D hD P ν (partState_cubeVertex_actPieceIndex D hD P hP so n S soA j x))
    (by
      intro j x y
      have hL : ∀ a a', ((cubeComplex (D.wireAct hD P).cubeEdgeMap hA inferInstance soA
          (∑ i, n i)).d j (j + 1) : Mat_.Hom _ _) a a' =
            cubeEdge (D.wireAct hD P).cubeEdgeMap inferInstance
              (cubeVertex soA (∑ i, n i) j a) (cubeVertex soA (∑ i, n i) (j + 1) a') :=
        fun a a' => congrFun (congrFun (cubeComplex_d _ hA inferInstance soA _ j) a) a'
      refine Eq.trans ?_ (congrArg (fun m => _ ≫ m) (hL _ _).symm)
      exact comp_smul_actSmoothingIso_hom D hD P ν
        (partState_cubeVertex_actPieceIndex D hD P hP so n S soA j x)
        (partState_cubeVertex_actPieceIndex D hD P hP so n S soA (j + 1) y) _ _ _
        (smul_operationComplex_d D hD P hP so n hdiag j x y))

end Composite

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} {L L' : OrientedTangleDiagram s₀}
  (T : ∀ j, OrientedTangleDiagram (ss j)) {n n' : Fin (d + 1) → ℤ}

/-- The sign of a slot after the slot `0`, for two families of shifts that agree there. -/
theorem slotShiftSign_succ_eq (h0 : n 0 = L.numNegative) (h0' : n' 0 = L'.numNegative)
    (hn : ∀ j : Fin d, n j.succ = n' j.succ) (l : Fin d) :
    slotShiftSign n' l.succ =
      slotShiftSign n l.succ * (-1) ^ (L.numNegative + L'.numNegative) := by
  have hk : ∀ k : ℕ, (k : ℤ).negOnePow = (-1) ^ k := fun k => by
    rw [Int.negOnePow_def, zpow_natCast]
  unfold slotShiftSign
  rw [sum_filter_lt_succ, sum_filter_lt_succ, Finset.sum_congr rfl fun l _ => hn l, h0, h0',
    Int.negOnePow_add, Int.negOnePow_add, hk, hk, pow_add, mul_mul_mul_comm, Int.units_mul_self,
    one_mul, mul_comm]

/-- The signs of the vertices of the two composite diagrams differ by the sign of the entry. -/
theorem cubeJoinSign_eq_mul_entrySign (h0 : n 0 = L.numNegative) (h0' : n' 0 = L'.numNegative)
    (hn : ∀ j : Fin d, n j.succ = n' j.succ) (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State) (h : tailState T u = tailState T u') :
    ((cubeJoinSign n' u' : ℤˣ) : ℤ) =
      (cubeJoinSign n u : ℤˣ) * entrySign T (L.numNegative + L'.numNegative) u := by
  have hz : ∀ n : Fin (d + 1) → ℤ, slotShiftSign n 0 = 1 := fun n => by
    unfold slotShiftSign
    rw [Finset.filter_false_of_mem fun l _ => Fin.not_lt_zero l, Finset.sum_empty,
      Int.negOnePow_zero]
  have hu : ∀ l : Fin d, cubeHeight (u' l.succ) = cubeHeight (u l.succ) := fun l =>
    congrArg cubeHeight (congrFun h l).symm
  have key : cubeJoinSign n' u' = cubeJoinSign n u *
      (-1) ^ ((L.numNegative + L'.numNegative) * ∑ l, cubeHeight (tailState T u l)) := by
    unfold cubeJoinSign
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hz, hz, one_pow, one_pow, one_mul, one_mul, pow_mul,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hu, slotShiftSign_succ_eq h0 h0' hn, mul_pow]
    rfl
  rw [key, Units.val_mul, Units.val_pow_eq_pow_val]
  rfl

variable {s : List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) s.length)
  (hD : D.IsDrawable)
  (m : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  {hP : ∀ i, IsCommCube (pieces L T i).cubeEdgeMap}
  {hP' : ∀ i, IsCommCube (pieces L' T i).cubeEdgeMap}
  {so : ∀ i, LinearOrder (pieces L T i).State} {so' : ∀ i, LinearOrder (pieces L' T i).State}
  {S S' : Fin (d + 1) → Finset ℤ}

/-- The entries of a morphism in the hole `0` and of the identities in the other holes, between
states of the pieces. -/
noncomputable def actSlotEntry : ∀ (i : Fin (d + 1)) (u : (pieces L T i).State)
    (u' : (pieces L' T i).State),
      Cob3l.of ((pieces L T i).smoothing u) ⟶ Cob3l.of ((pieces L' T i).smoothing u') :=
  Fin.cases
    (motive := fun i => ∀ (u : (pieces L T i).State) (u' : (pieces L' T i).State),
      Cob3l.of ((pieces L T i).smoothing u) ⟶ Cob3l.of ((pieces L' T i).smoothing u'))
    m fun j => cubeDelta fun v => Cob3l.of ((T j).smoothing v)

/-- The family of entries that `D` composes. -/
theorem actSlotEntry_eq_actFamily (u : ∀ i, (pieces L T i).State)
    (u' : ∀ i, (pieces L' T i).State) :
    (fun i => actSlotEntry T m i (u i) (u' i)) = actFamily m T u u' :=
  funext (Fin.cases rfl fun _ => rfl)

/-- The entries of the morphism that `D` composes from a morphism of the complexes in its hole `0`
and from the identities of the complexes in its other holes. -/
theorem operationMap_f_apply (hn : ∀ j : Fin d, n j.succ = n' j.succ)
    (f : ∀ i, actPieceComplex (pieces L T) hP so n i ⟶ actPieceComplex (pieces L' T) hP' so' n' i)
    (hf : ∀ i j, (f i).f j = cubeMatrix (actSlotEntry T m i) (so i) (n i) j (so' i) (n' i) j)
    (hS : ∀ i q, q ∉ S i → Limits.IsZero ((actPieceComplex (pieces L T) hP so n i).X q))
    (hS' : ∀ i q, q ∉ S' i → Limits.IsZero ((actPieceComplex (pieces L' T) hP' so' n' i).X q))
    (j : ℤ) (x : {x : ∀ i, (flatObj (actPieceComplex (pieces L T) hP so n i) (S i)).ι //
      ∑ i, ((x i).1 : ℤ) = j})
    (y : {y : ∀ i, (flatObj (actPieceComplex (pieces L' T) hP' so' n' i) (S' i)).ι //
      ∑ i, ((y i).1 : ℤ) = j}) :
    ((operationMap (D.isSlotAdditive_coblOp hD) f S S' hS hS').f j : Mat_.Hom _ _) x y =
      D.coblMap hD (actFamily m T (actPieceVertex (pieces L T) hP so n S x.1)
        (actPieceVertex (pieces L' T) hP' so' n' S' y.1)) := by
  rw [← actSlotEntry_eq_actFamily]
  by_cases h : ∀ i, ((x.1 i).1 : ℤ) = (y.1 i).1
  · exact congrArg (D.coblMap hD) (funext fun i => flatMap_apply_of_eq (hf i) (x.1 i) (y.1 i) (h i))
  · have hF := D.isSlotAdditive_coblOp hD
    have h1 : ((operationMap hF f S S' hS hS').f j : Mat_.Hom _ _) x y = 0 := by
      obtain ⟨i, hi⟩ := not_forall.1 h
      exact hF.map_eq_zero _ i (flatMap_apply_of_ne (f i) (x.1 i) (y.1 i) hi)
    have h2 : ∃ l : Fin d, (actPieceVertex (pieces L T) hP so n S x.1 l.succ : (T l).State) ≠
        actPieceVertex (pieces L' T) hP' so' n' S' y.1 l.succ := by
      by_contra hne
      have h3 : ∀ l : Fin d, ((x.1 l.succ).1 : ℤ) = (y.1 l.succ).1 := fun l => by
        have h4 := cubeHeight_flatVertex (pieces L T l.succ).cubeEdgeMap (hP l.succ) inferInstance
          (so l.succ) (n l.succ) (S l.succ) (x.1 l.succ)
        have h5 := cubeHeight_flatVertex (pieces L' T l.succ).cubeEdgeMap (hP' l.succ) inferInstance
          (so' l.succ) (n' l.succ) (S' l.succ) (y.1 l.succ)
        have h6 := congrArg (fun u : (T l).State => (cubeHeight u : ℤ))
          (not_not.1 (not_exists.1 hne l))
        have h7 := h4.symm.trans (h6.trans h5)
        have h8 := hn l
        omega
      refine h (Fin.cases ?_ h3)
      have h8 := x.2.trans y.2.symm
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun l _ => h3 l] at h8
      exact add_right_cancel h8
    obtain ⟨l, hl⟩ := h2
    exact h1.trans (hF.map_eq_zero _ l.succ
      (cubeDelta_of_ne (fun v => Cob3l.of ((T l).smoothing v)) hl)).symm

/-- The morphism that `D` composes vanishes between states of the pieces that differ outside the
hole `0`. -/
theorem coblMap_actFamily_eq_zero (u : ∀ i, (pieces L T i).State) (u' : ∀ i, (pieces L' T i).State)
    (h : tailState T u ≠ tailState T u') : D.coblMap hD (actFamily m T u u') = 0 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h
  exact (D.isSlotAdditive_coblOp hD).map_eq_zero _ l.succ
    (cubeDelta_of_ne (fun v => Cob3l.of ((T l).smoothing v)) hl)

variable
  (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L T j).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L' T j).arcs)

/-- The entries between the smoothings of the two composite diagrams are the morphisms that `D`
composes, up to the signs of the two states. -/
theorem comp_smul_actSmoothingIso_wireEntry (h0 : n 0 = L.numNegative)
    (h0' : n' 0 = L'.numNegative) (hn : ∀ j : Fin d, n j.succ = n' j.succ)
    {u : ∀ i, (pieces L T i).State} {u' : ∀ i, (pieces L' T i).State}
    {a : (D.wireAct hD (pieces L T)).State} {a' : (D.wireAct hD (pieces L' T)).State}
    (h : D.partState (pieces L T) a = u) (h' : D.partState (pieces L' T) a' = u')
    {M : operationCubeObj (D.coblOp hD)
        (fun i (v : (pieces L T i).State) => Cob3l.of ((pieces L T i).smoothing v)) (cubeJoin u) ⟶
      operationCubeObj (D.coblOp hD)
        (fun i (v : (pieces L' T i).State) => Cob3l.of ((pieces L' T i).smoothing v)) (cubeJoin u')}
    (hM : M = D.coblMap hD (actFamily m T u u')) :
    M ≫ (cubeJoinSign n' u' • actSmoothingIso D hD (pieces L' T) ν' h').hom =
      (cubeJoinSign n u • actSmoothingIso D hD (pieces L T) ν h).hom ≫
        wireEntry D hD m T ν ν' a a' := by
  subst h h'
  have key : (actComposedIso D hD (pieces L T) ν a).hom ≫ wireEntry D hD m T ν ν' a a' =
      entrySign T (L.numNegative + L'.numNegative) (D.partState (pieces L T) a) •
        (M ≫ (actComposedIso D hD (pieces L' T) ν' a').hom) := by
    rw [wireEntry_eq, Preadditive.comp_zsmul, hM]
    exact congrArg _ (Iso.inv_hom_id_assoc (D.sameClosedCurveIso hD (pieces L T) ν a) _)
  simp only [Preadditive.smul_iso_hom, Units.smul_def, actSmoothingIso, eqToIso_refl,
    Iso.refl_trans, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  rw [key, smul_smul]
  by_cases ht : tailState T (D.partState (pieces L T) a) =
      tailState T (D.partState (pieces L' T) a')
  · rw [cubeJoinSign_eq_mul_entrySign T h0 h0' hn _ _ ht]
  · have hM0 : M = 0 := hM.trans (coblMap_actFamily_eq_zero T D hD m _ _ ht)
    rw [hM0, Limits.zero_comp, smul_zero, smul_zero]

/-- The isomorphisms `actComplexIso` are natural in the piece in the hole `0`: a chain map in the
hole `0` with the entries `m`, and the identities in the other holes, induce the chain map with the
entries `wireEntry`. -/
theorem operationMap_comp_actComplexIso_hom (h0 : n 0 = L.numNegative) (h0' : n' 0 = L'.numNegative)
    (hn : ∀ j : Fin d, n j.succ = n' j.succ)
    (f : ∀ i, actPieceComplex (pieces L T) hP so n i ⟶ actPieceComplex (pieces L' T) hP' so' n' i)
    (hf : ∀ i j, (f i).f j = cubeMatrix (actSlotEntry T m i) (so i) (n i) j (so' i) (n' i) j)
    (hS : ∀ i q, q ∉ S i → Limits.IsZero ((actPieceComplex (pieces L T) hP so n i).X q))
    (hS' : ∀ i q, q ∉ S' i → Limits.IsZero ((actPieceComplex (pieces L' T) hP' so' n' i).X q))
    (soA : LinearOrder (D.wireAct hD (pieces L T)).State)
    (soA' : LinearOrder (D.wireAct hD (pieces L' T)).State)
    (hA : IsCommCube (D.wireAct hD (pieces L T)).cubeEdgeMap)
    (hA' : IsCommCube (D.wireAct hD (pieces L' T)).cubeEdgeMap)
    (hSt : ∀ i (t : (pieces L T i).State), (cubeHeight t : ℤ) - n i ∈ S i)
    (hSt' : ∀ i (t : (pieces L' T i).State), (cubeHeight t : ℤ) - n' i ∈ S' i)
    (hdiag : ∀ i (u : (pieces L T i).State), (pieces L T i).cubeEdgeMap u u = 𝟙 _)
    (hdiag' : ∀ i (u : (pieces L' T i).State), (pieces L' T i).cubeEdgeMap u u = 𝟙 _)
    {w : ∀ (a : (D.wireAct hD (pieces L T)).State) (a' : (D.wireAct hD (pieces L' T)).State),
      Cob3l.of ((D.wireAct hD (pieces L T)).smoothing a) ⟶
        Cob3l.of ((D.wireAct hD (pieces L' T)).smoothing a')}
    (hw : ∀ a a', w a a' = wireEntry D hD m T ν ν' a a')
    (g : cubeComplex (D.wireAct hD (pieces L T)).cubeEdgeMap hA inferInstance soA (∑ i, n i) ⟶
      cubeComplex (D.wireAct hD (pieces L' T)).cubeEdgeMap hA' inferInstance soA' (∑ i, n' i))
    (hg : ∀ j, g.f j = cubeMatrix w soA (∑ i, n i) j soA' (∑ i, n' i) j) :
    operationMap (D.isSlotAdditive_coblOp hD) f S S' hS hS' ≫
        (actComplexIso D hD (pieces L' T) ν' hP' so' n' S' soA' hA' hSt' hdiag').hom =
      (actComplexIso D hD (pieces L T) ν hP so n S soA hA hSt hdiag).hom ≫ g := by
  refine comp_complexIsoOfEquiv_hom _ _ _ _ _ _ _ _ fun j x y => ?_
  have hL : ∀ a a', (g.f j : Mat_.Hom _ _) a a' = wireEntry D hD m T ν ν'
      (cubeVertex soA (∑ i, n i) j a) (cubeVertex soA' (∑ i, n' i) j a') :=
    fun a a' => (congrFun (congrFun (hg j) a) a').trans (hw _ _)
  refine Eq.trans ?_ (congrArg (fun k => _ ≫ k) (hL _ _).symm)
  exact comp_smul_actSmoothingIso_wireEntry T D hD m ν ν' h0 h0' hn
    (partState_cubeVertex_actPieceIndex D hD (pieces L T) hP so n S soA j x)
    (partState_cubeVertex_actPieceIndex D hD (pieces L' T) hP' so' n' S' soA' j y)
    (operationMap_f_apply T D hD m hn f hf hS hS' j x y)

end Act

section Bracket

variable {s : List Bool} (X Y : OrientedTangleDiagram s) (so : LinearOrder X.State)
  (so' : LinearOrder Y.State)

/-- The complex of the cube of a tangle diagram, as a formal complex. -/
noncomputable abbrev cubeKom : Kom (Mat_ (Cob3l s.length)) :=
  ⟨cubeComplex X.cubeEdgeMap
      (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1 inferInstance so
      X.numNegative,
    finiteLength_cubeComplex _ _ _ _ _⟩

/-- The Khovanov bracket, regarded within `Kob`, is the complex of the cube. -/
noncomputable def bracketCubeIso :
    (toKob s.length).obj (khovanovBracket X inferInstance so) ≅ cubeKom X so :=
  ObjectProperty.isoMk _ (eqToIso (toKob_obj_khovanovBracket_obj X inferInstance so))

variable (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
  (hm : IsChainMap X Y m)

/-- The chain map with given entries between the complexes of the cubes of two tangle diagrams. -/
noncomputable def cubeKomHom : cubeKom X so ⟶ cubeKom Y so' :=
  ObjectProperty.homMk (cubeComplexHom
    (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1
    (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable Y.toTangleDiagram).1
    inferInstance so X.numNegative inferInstance so' Y.numNegative m hm)

/-- The chain map with given entries between the brackets is the chain map with these entries
between the complexes of the cubes. -/
theorem bracketMap_comp_bracketCubeIso_hom :
    bracketMap X Y so so' m hm ≫ (bracketCubeIso Y so').hom =
      (bracketCubeIso X so).hom ≫ cubeKomHom X Y so so' m hm := by
  refine ObjectProperty.hom_ext _ ?_
  have hX := toKob_obj_khovanovBracket_obj X inferInstance so
  have hY := toKob_obj_khovanovBracket_obj Y inferInstance so'
  change (eqToHom hX ≫ _ ≫ eqToHom hY.symm) ≫ eqToHom hY = eqToHom hX ≫ _
  rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

end Bracket

section Final

variable {d : ℕ} {s₀ s : List Bool} {ss : Fin d → List Bool}
  (so : ∀ {s : List Bool} (X : OrientedTangleDiagram s), LinearOrder X.State)
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
  (T : ∀ j, OrientedTangleDiagram (ss j)) (L : OrientedTangleDiagram s₀)
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)

/-- The degrees of the summands of the complex of a cube with `c` coordinates and the shift `n`. -/
noncomputable abbrev cubeDegrees (i : Fin (d + 1)) : Finset ℤ :=
  Finset.Icc (-((withActive L T i).numNegative : ℤ))
    (Fintype.card (withActive L T i).Crossing - (withActive L T i).numNegative)

/-- The negative crossings of a composite diagram are those of the pieces. -/
theorem natCast_numNegative_composite :
    ((D.composite (withActive L T) J ν hJ).numNegative : ℤ) =
      ∑ i, ((withActive L T i).numNegative : ℤ) := by
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (D.toPlanarArcCode.toArcDiagram.numNegative_wireActOriented
    D.toPlanarArcCode.isRegions.1 D.oriented (withActive L T))

/-- The complex of the cube of a piece is zero outside its degrees. -/
theorem isZero_cubeKom_X (i : Fin (d + 1)) (q : ℤ) (hq : q ∉ cubeDegrees T L i) :
    Limits.IsZero ((cubeKom (withActive L T i) (so _)).obj.X q) :=
  isZero_cubeComplex_X _ (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable (pieces L T i)).1 _ _ _
    q (by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hq
      exact hq)

/-- The degree of a state of a piece. -/
theorem cubeHeight_sub_mem_cubeDegrees (i : Fin (d + 1)) (t : (pieces L T i).State) :
    (cubeHeight t : ℤ) - (withActive L T i).numNegative ∈ cubeDegrees T L i := by
  have h : cubeHeight t ≤ Fintype.card (withActive L T i).Crossing := cubeHeight_le t
  rw [Finset.mem_Icc]
  constructor <;> omega

/-- The map of the cube of a piece from a state to itself is the identity. -/
theorem cubeEdgeMap_pieces_self (i : Fin (d + 1)) (u : (pieces L T i).State) :
    (pieces L T i).cubeEdgeMap u u = 𝟙 _ :=
  (pieces L T i).cubeEdgeMap_self (fun _ q => (withActive L T i).planar.smoothing_pair _ q) u

/-- The formal complex that `D` makes of the complexes of the cubes of the pieces is isomorphic to
the complex of the cube of the composite diagram. -/
noncomputable def actCubeKomIso :
    complexOperation (D.toPlanarArcCode.toArcDiagram.coblOp D.toPlanarArcCode.isRegions.1)
        (fun i => cubeKom (withActive L T i) (so _)) ≅
      cubeKom (D.composite (withActive L T) J ν hJ) (so _) :=
  ObjectProperty.isoMk _ (operationComplexIso
      (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp D.toPlanarArcCode.isRegions.1)
      (fun i => (cubeKom (withActive L T i) (so _)).obj)
      (fun i => nonzeroDegrees (cubeKom (withActive L T i) (so _))) (cubeDegrees T L)
      (fun _ => isZero_of_notMem_nonzeroDegrees _) (isZero_cubeKom_X so T L) ≪≫
    actComplexIso D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1 (pieces L T) ν
      (fun i => (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable (pieces L T i)).1)
      (fun i => so (withActive L T i)) (fun i => (withActive L T i).numNegative) (cubeDegrees T L)
      (so (D.composite (withActive L T) J ν hJ))
      (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable
        (D.composite (withActive L T) J ν hJ).toTangleDiagram).1
      (cubeHeight_sub_mem_cubeDegrees T L) (cubeEdgeMap_pieces_self T L) ≪≫
    cubeComplexCast (D.composite (withActive L T) J ν hJ).cubeEdgeMap _ inferInstance
      (so (D.composite (withActive L T) J ν hJ)) (natCast_numNegative_composite D T L J ν hJ).symm)

variable {L} (L' : OrientedTangleDiagram s₀) {m' : ℕ}
  (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (hf : IsChainMap L L' f)

/-- The isomorphisms with the complexes of the cubes of the composite diagrams are natural. -/
theorem complexOperationMap_comp_actCubeKomIso_hom
    (g : ∀ i, cubeKom (withActive L T i) (so _) ⟶ cubeKom (withActive L' T i) (so _))
    (hg : ∀ i j, (g i).hom.f j = cubeMatrix (actSlotEntry T f i) (so (withActive L T i))
      (withActive L T i).numNegative j (so (withActive L' T i)) (withActive L' T i).numNegative j)
    (C : cubeKom (D.composite (withActive L T) J ν hJ) (so _) ⟶
      cubeKom (D.composite (withActive L' T) J' ν' hJ') (so _))
    (hC : ∀ j, C.hom.f j = cubeMatrix (D.tangleActEntry f T J ν hJ J' ν' hJ')
      (so _) (D.composite (withActive L T) J ν hJ).numNegative j
      (so _) (D.composite (withActive L' T) J' ν' hJ').numNegative j) :
    complexOperationMap
          (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp D.toPlanarArcCode.isRegions.1) g ≫
        (actCubeKomIso so D T L' J' ν' hJ').hom =
      (actCubeKomIso so D T L J ν hJ).hom ≫ C := by
  have hF := D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp D.toPlanarArcCode.isRegions.1
  have hN := natCast_numNegative_composite D T L J ν hJ
  have hN' := natCast_numNegative_composite D T L' J' ν' hJ'
  have h₁ := operationMap_comp_operationComplexIso_hom hF (fun i => (g i).hom)
    (fun _ => isZero_of_notMem_nonzeroDegrees _) (isZero_cubeKom_X so T L)
    (fun _ => isZero_of_notMem_nonzeroDegrees _) (isZero_cubeKom_X so T L')
  have h₂ := operationMap_comp_actComplexIso_hom T D.toPlanarArcCode.toArcDiagram
    D.toPlanarArcCode.isRegions.1 f ν ν' (n := fun i => (withActive L T i).numNegative)
    (n' := fun i => (withActive L' T i).numNegative)
    (hP := fun i => (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable (pieces L T i)).1)
    (hP' := fun i => (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable (pieces L' T i)).1)
    rfl rfl (fun _ => rfl) (fun i => (g i).hom) hg
    (isZero_cubeKom_X so T L) (isZero_cubeKom_X so T L') (so (D.composite (withActive L T) J ν hJ))
    (so (D.composite (withActive L' T) J' ν' hJ'))
    (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable
      (D.composite (withActive L T) J ν hJ).toTangleDiagram).1
    (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable
      (D.composite (withActive L' T) J' ν' hJ').toTangleDiagram).1
    (cubeHeight_sub_mem_cubeDegrees T L) (cubeHeight_sub_mem_cubeDegrees T L')
    (cubeEdgeMap_pieces_self T L) (cubeEdgeMap_pieces_self T L')
    (D.tangleActEntry_eq f T J ν hJ J' ν' hJ')
    ((cubeComplexCast _ _ _ _ hN.symm).hom ≫ C.hom ≫ (cubeComplexCast _ _ _ _ hN'.symm).inv)
    (cubeComplexCast_comp_f hN.symm hN'.symm hC)
  exact ObjectProperty.hom_ext _ (comp_eq_comp_of_three_squares h₁ h₂ (Iso.inv_hom_id _))

/-- The family of a morphism in the hole `0` and of the identities in the other holes. -/
noncomputable def actSlotMap (Ψ : (toKob s₀.length).obj (khovanovBracket L inferInstance (so L)) ⟶
      (toKob s₀.length).obj (khovanovBracket L' inferInstance (so L'))) :
    ∀ i, (toKob _).obj (khovanovBracket (withActive L T i) inferInstance (so _)) ⟶
      (toKob _).obj (khovanovBracket (withActive L' T i) inferInstance (so _)) :=
  Fin.cases (motive := fun i =>
    (toKob _).obj (khovanovBracket (withActive L T i) inferInstance (so _)) ⟶
      (toKob _).obj (khovanovBracket (withActive L' T i) inferInstance (so _))) Ψ fun _ => 𝟙 _

/-- The entries of this family, between the complexes of the cubes. -/
theorem actSlotMap_apply (i : Fin (d + 1)) (j : ℤ) :
    ((bracketCubeIso (withActive L T i) (so _)).inv ≫
        actSlotMap so T L' (bracketMap L L' (so L) (so L') f hf) i ≫
          (bracketCubeIso (withActive L' T i) (so _)).hom).hom.f j =
      cubeMatrix (actSlotEntry T f i) (so (withActive L T i)) (withActive L T i).numNegative j
        (so (withActive L' T i)) (withActive L' T i).numNegative j := by
  refine Fin.cases ?_ (fun l => ?_) i
  · have h : (bracketCubeIso L (so L)).inv ≫ bracketMap L L' (so L) (so L') f hf ≫
        (bracketCubeIso L' (so L')).hom = _ :=
      (Iso.inv_comp_eq _).2 (bracketMap_comp_bracketCubeIso_hom L L' (so L) (so L') f hf)
    exact congrArg (fun g : cubeKom L (so L) ⟶ cubeKom L' (so L') => g.hom.f j) h
  · have h : (bracketCubeIso (T l) (so (T l))).inv ≫ 𝟙 _ ≫ (bracketCubeIso (T l) (so (T l))).hom =
        𝟙 _ := by
      rw [Category.id_comp, Iso.inv_hom_id]
    exact (congrArg (fun g : cubeKom (T l) (so (T l)) ⟶ cubeKom (T l) (so (T l)) => g.hom.f j)
      h).trans (cubeMatrix_cubeDelta (fun v => Cob3l.of ((T l).smoothing v)) (so (T l))
        (T l).numNegative j).symm

variable (L) in
/-- **The bracket of a composite diagram is the complex that the operation of `D` makes of the
brackets of the pieces.**  On the summands of this isomorphism stand, with signs, the product
cobordisms between the same curves: it is `BarNatan.actComplexIso` on the complexes of the cubes. -/
noncomputable def OrientedPlanarArcCode.compositeBracketIso :
    D.toPlanarArcCode.toArcDiagram.complexOp D.toPlanarArcCode.isRegions.1
        (fun i => (toKob _).obj (khovanovBracket (withActive L T i) inferInstance (so _))) ≅
      (toKob s.length).obj
        (khovanovBracket (D.composite (withActive L T) J ν hJ) inferInstance (so _)) :=
  complexOperationIso
      (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp D.toPlanarArcCode.isRegions.1)
      (fun i => bracketCubeIso (withActive L T i) (so _)) ≪≫
    actCubeKomIso so D T L J ν hJ ≪≫
      (bracketCubeIso (D.composite (withActive L T) J ν hJ) (so _)).symm

/-- **The entries `tangleActEntry` are the entries of the morphism `D(Ψ, I, …, I)`** that the
operation of a planar arc diagram `D` on formal complexes makes of a chain map `Ψ` in the hole `0`
and of the identities in the other holes: for all diagrams `T j` in the other holes and every chain
map `Ψ` between the brackets of two diagrams `L` and `L'`, given by its entries `f`, the chain map
with the entries `D.tangleActEntry f` is `D(Ψ, I, …, I)`, the brackets of the composite diagrams
being identified with the complexes that `D` makes of the brackets of the pieces.  Every chain map
between the brackets is given by entries, by `BarNatan.exists_eq_bracketMap`. -/
theorem OrientedPlanarArcCode.bracketMap_tangleActEntry_eq_complexOperationMap :
    bracketMap (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
        (so _) (so _) (D.tangleActEntry f T J ν hJ J' ν' hJ')
        (D.isChainMap_tangleActEntry f T J ν hJ J' ν' hJ' hf) =
      (D.compositeBracketIso so T L J ν hJ).inv ≫
        complexOperationMap
            (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp D.toPlanarArcCode.isRegions.1)
            (actSlotMap so T L' (bracketMap L L' (so L) (so L') f hf)) ≫
          (D.compositeBracketIso so T L' J' ν' hJ').hom := by
  have hF := D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp D.toPlanarArcCode.isRegions.1
  have h₁ : complexOperationMap hF (actSlotMap so T L' (bracketMap L L' (so L) (so L') f hf)) ≫
        (complexOperationIso hF fun i => bracketCubeIso (withActive L' T i) (so _)).hom =
      (complexOperationIso hF fun i => bracketCubeIso (withActive L T i) (so _)).hom ≫
        complexOperationMap hF fun i => (bracketCubeIso (withActive L T i) (so _)).inv ≫
          actSlotMap so T L' (bracketMap L L' (so L) (so L') f hf) i ≫
            (bracketCubeIso (withActive L' T i) (so _)).hom := by
    refine (complexOperationMap_comp hF _ _).symm.trans
      (Eq.trans ?_ (complexOperationMap_comp hF _ _))
    exact congrArg (complexOperationMap hF) (funext fun i => (Iso.hom_inv_id_assoc _ _).symm)
  have h₂ := complexOperationMap_comp_actCubeKomIso_hom so D T J ν hJ L' J' ν' hJ' f _
    (actSlotMap_apply so T L' f hf)
    (cubeKomHom _ _ (so _) (so _) _ (D.isChainMap_tangleActEntry f T J ν hJ J' ν' hJ' hf))
    fun _ => rfl
  have h₃ := bracketMap_comp_bracketCubeIso_hom (D.composite (withActive L T) J ν hJ)
    (D.composite (withActive L' T) J' ν' hJ') (so _) (so _) (D.tangleActEntry f T J ν hJ J' ν' hJ')
    (D.isChainMap_tangleActEntry f T J ν hJ J' ν' hJ' hf)
  exact (Iso.eq_inv_comp _).2 (comp_eq_comp_of_three_squares h₁
    (h₂.trans (congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2 h₃).symm)) (Iso.hom_inv_id _)).symm

end Final

/-- **The entries `actEntry` are the entries of the morphism `D(Ψ, I, …, I)`**, for a planar arc
diagram `D` without marked points on its outer circle. -/
theorem OrientedPlanarArcCode.bracketMap_actEntry_eq_complexOperationMap {d : ℕ} {s₀ : List Bool}
    {ss : Fin d → List Bool}
    (so : ∀ {s : List Bool} (X : OrientedTangleDiagram s), LinearOrder X.State)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) {L : OrientedTangleDiagram s₀}
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J) (L' : OrientedTangleDiagram s₀)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J')
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (hf : IsChainMap L L' f) :
    bracketMap (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
        (so _) (so _) (D.actEntry f T J ν hJ J' ν' hJ')
        (D.isChainMap_actEntry f T J ν hJ J' ν' hJ' hf) =
      (D.compositeBracketIso so T L J ν hJ).inv ≫
        complexOperationMap
            (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp D.toPlanarArcCode.isRegions.1)
            (actSlotMap so T L' (bracketMap L L' (so L) (so L') f hf)) ≫
          (D.compositeBracketIso so T L' J' ν' hJ').hom := by
  refine Eq.trans ?_
    (D.bracketMap_tangleActEntry_eq_complexOperationMap so T J ν hJ L' J' ν' hJ' f hf)
  congr 1
  exact (D.tangleActEntry_eq_actEntry f T J ν hJ J' ν' hJ').symm

end BarNatan
