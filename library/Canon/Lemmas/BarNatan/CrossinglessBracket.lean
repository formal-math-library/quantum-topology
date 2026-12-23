/-
Chain maps between the Khovanov brackets of tangle diagrams without crossings.
-/
import Canon.BarNatan.Bracket
import Canon.Lemmas.BarNatan.BracketCube
import Canon.Lemmas.BarNatan.BracketOperation
import Canon.Lemmas.BarNatan.CubeHom
import Canon.Lemmas.BarNatan.KhovanovFunctor

/-!
# Brackets of diagrams without crossings

The Khovanov bracket of a tangle diagram without crossings is one smoothing in degree `0`, so a
chain map between two such brackets is one morphism of `Cob3l`, and nothing is lost modulo
homotopy.

## Main definitions and results

* `BarNatan.crossinglessHom`: the chain map between the brackets, regarded within `Kob`, of two
  diagrams without crossings that has a given entry.
* `BarNatan.crossinglessHom_comp`, `BarNatan.crossinglessHom_zsmul_cubeDelta`,
  `BarNatan.crossinglessHom_zero`: these chain maps are composed by composing their entries;
  multiples of the identity entry give multiples of the identity, and the zero entry gives zero.
* `BarNatan.isIso_crossinglessHom`: such a chain map is an isomorphism when its entry is one.
* `BarNatan.eq_of_quotient_map_crossinglessHom_eq`: two such chain maps that are homotopic have
  the same entry.
* `BarNatan.quotient_map_zsmul_id_ne_zero`: for a link diagram without crossings, no nonzero
  multiple of the identity of its bracket is null-homotopic.
-/

open CategoryTheory

namespace BarNatan

section Homotopy

variable {C : Type*} [Category C] [Preadditive C]

/-- Homotopic chain maps agree in a degree whose two neighbouring chain objects, the next one
of the source and the previous one of the target, are zero. -/
theorem f_zero_eq_of_homotopy {K L : CochainComplex C ℤ} (hK : Limits.IsZero (K.X 1))
    (hL : Limits.IsZero (L.X (-1))) {f g : K ⟶ L} (H : Homotopy f g) : f.f 0 = g.f 0 := by
  have h := H.comm 0
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (-1) 0 from by simp),
    hK.eq_of_tgt (K.d 0 1) 0, hL.eq_of_tgt (H.hom 0 (-1)) 0, Limits.zero_comp,
    Limits.zero_comp, zero_add, zero_add] at h
  exact h

variable [Limits.HasZeroObject C]

omit [Limits.HasZeroObject C] in
/-- Two morphisms of formal complexes with the same class modulo homotopy, both given by chain
maps between complexes equal to the underlying ones, agree in degree `0` when the neighbouring
chain objects are zero. -/
theorem f_zero_eq_of_quotient_map_eq {K K' L L' : Kom C} {X Y : CochainComplex C ℤ}
    (p : K' = K) (q : L = L') (e : K.obj = X) (e' : L.obj = Y) (hX : Limits.IsZero (X.X 1))
    (hY : Limits.IsZero (Y.X (-1))) {f g : X ⟶ Y}
    (h : (KomH.quotient C).map (eqToHom p ≫ (ObjectProperty.homMk
        (eqToHom e ≫ f ≫ eqToHom e'.symm) : K ⟶ L) ≫ eqToHom q) =
      (KomH.quotient C).map (eqToHom p ≫ (ObjectProperty.homMk
        (eqToHom e ≫ g ≫ eqToHom e'.symm) : K ⟶ L) ≫ eqToHom q)) : f.f 0 = g.f 0 := by
  subst p q e e'
  obtain ⟨H⟩ := (@CategoryTheory.Quotient.functor_map_eq_iff _ _ (Kom.homotopic C)
    Kom.congruence_homotopic _ _ _ _).1 h
  have h0 := f_zero_eq_of_homotopy hX hY H
  simpa using h0

end Homotopy

section Crossingless

variable {s : List Bool} {X Y Z : OrientedTangleDiagram s}

/-- The state of a diagram without crossings. -/
def crossinglessState (h : X.numCrossings = 0) : X.State := fun c => (Fin.cast h c).elim0

/-- A diagram without crossings has one state. -/
theorem state_eq_of_crossingless (h : X.numCrossings = 0) (a b : X.State) : a = b :=
  funext fun c => (Fin.cast h c).elim0

/-- The state of a diagram without crossings lies in the layer of degree `0` of its cube, and
in no other. -/
theorem mem_cubeLayer_of_crossingless (h : X.numCrossings = 0) (a : X.State) (j : ℤ) :
    a ∈ cubeLayer X.Crossing X.numNegative j ↔ j = 0 := by
  rw [mem_cubeLayer_iff, X.numNegative_eq_zero h,
    show cubeHeight a = 0 from Finset.card_eq_zero.2
      (Finset.filter_eq_empty_iff.2 fun c => (Fin.cast h c).elim0)]
  constructor <;> intro h' <;> push_cast at h' ⊢ <;> omega

/-- The cube of a diagram without crossings has no square faces. -/
theorem isCommCube_of_crossingless (h : X.numCrossings = 0) : IsCommCube X.cubeFreeMap :=
  TangleDiagram.isCommCube_cubeFreeMap_of_numCrossings_le_one _ (h ▸ Nat.zero_le 1)

/-- Between the cubes of two diagrams without crossings all families of entries commute with
the edge maps, of which there are none. -/
theorem cubeEdge_comm_of_crossingless (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')) :
    ∀ j : ℤ, ∀ a ∈ cubeLayer X.Crossing X.numNegative j,
      ∀ a' ∈ cubeLayer Y.Crossing Y.numNegative (j + 1),
        ∑ b', m a b' ≫ cubeEdge Y.cubeEdgeMap inferInstance b' a' =
          ∑ b, cubeEdge X.cubeEdgeMap inferInstance a b ≫ m b a' := by
  intro j a ha a' ha'
  rw [mem_cubeLayer_of_crossingless hX] at ha
  rw [mem_cubeLayer_of_crossingless hY] at ha'
  omega

/-- The chain map between the Khovanov brackets, regarded within `Kob`, of two tangle diagrams
without crossings that has the entries `m` between their smoothings; the states are ordered by
`so` and `so'`. -/
noncomputable def crossinglessHom (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')) :
    (toKob s.length).obj (khovanovBracket X inferInstance so) ⟶
      (toKob s.length).obj (khovanovBracket Y inferInstance so') :=
  eqToHom (toKob_obj_khovanovBracket_of_isCommCube X (isCommCube_of_crossingless hX)
      inferInstance so) ≫
    ObjectProperty.homMk
      (eqToHom (bracket_obj_of_isCommCube X
          ((isCommCube_of_crossingless hX).map_functor (Cob3l.quotient _)) inferInstance so) ≫
        cubeComplexHom ((isCommCube_of_crossingless hX).map_functor (Cob3l.quotient _))
          ((isCommCube_of_crossingless hY).map_functor (Cob3l.quotient _)) inferInstance so
          X.numNegative inferInstance so' Y.numNegative m
          (cubeEdge_comm_of_crossingless hX hY m) ≫
        eqToHom (bracket_obj_of_isCommCube Y
          ((isCommCube_of_crossingless hY).map_functor (Cob3l.quotient _)) inferInstance
          so').symm) ≫
    eqToHom (toKob_obj_khovanovBracket_of_isCommCube Y (isCommCube_of_crossingless hY)
      inferInstance so').symm

/-- Composing two morphisms that are read between equal objects. -/
theorem eqToHom_conj_comp {C : Type*} [Category C] {A A' B B' D D' : C} (hA : A' = A)
    (hB : B = B') (hB' : B' = B) (hD : D = D') (f : A ⟶ B) (g : B ⟶ D) :
    (eqToHom hA ≫ f ≫ eqToHom hB) ≫ eqToHom hB' ≫ g ≫ eqToHom hD =
      eqToHom hA ≫ (f ≫ g) ≫ eqToHom hD := by
  subst hA hB hD
  simp

/-- An integer multiple of the identity, read between equal objects. -/
theorem eqToHom_conj_zsmul_id {C : Type*} [Category C] [Preadditive C] {A A' : C} (h : A' = A)
    (h' : A = A') (n : ℤ) : eqToHom h ≫ (n • 𝟙 A) ≫ eqToHom h' = n • 𝟙 A' := by
  subst h
  simp

/-- The zero morphism, read between equal objects. -/
theorem eqToHom_conj_zero {C : Type*} [Category C] [Limits.HasZeroMorphisms C] {A A' B B' : C}
    (h : A' = A) (h' : B = B') : eqToHom h ≫ (0 : A ⟶ B) ≫ eqToHom h' = 0 := by
  simp

/-- Chain maps between the brackets of diagrams without crossings are composed by composing
their entries. -/
theorem crossinglessHom_comp (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (hZ : Z.numCrossings = 0) (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (so'' : LinearOrder Z.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (m' : ∀ (a : Y.State) (a' : Z.State), Cob3l.of (Y.smoothing a) ⟶ Cob3l.of (Z.smoothing a')) :
    crossinglessHom hX hY so so' m ≫ crossinglessHom hY hZ so' so'' m' =
      crossinglessHom hX hZ so so'' fun a c =>
        m a (crossinglessState hY) ≫ m' (crossinglessState hY) c := by
  unfold crossinglessHom
  refine (eqToHom_conj_comp _ _ _ _ _ _).trans ?_
  refine congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_
  refine ObjectProperty.hom_ext _ ?_
  refine (eqToHom_conj_comp _ _ _ _ _ _).trans ?_
  refine congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_
  ext j : 1
  change cubeMatrix m so X.numNegative j so' Y.numNegative j ≫
    cubeMatrix m' so' Y.numNegative j so'' Z.numNegative j =
    cubeMatrix (fun a c => m a (crossinglessState hY) ≫ m' (crossinglessState hY) c)
      so X.numNegative j so'' Z.numNegative j
  rw [cubeMatrix_comp]
  refine cubeMatrix_congr fun a ha c _ => ?_
  rw [mem_cubeLayer_of_crossingless hX] at ha
  subst ha
  rw [Finset.sum_eq_single (crossinglessState hY)]
  · intro b _ hb
    exact absurd (state_eq_of_crossingless hY b (crossinglessState hY)) hb
  · intro hb
    exact absurd ((mem_cubeLayer_of_crossingless hY (crossinglessState hY) 0).2 rfl) hb

/-- The chain map between the brackets of a diagram without crossings whose entries are an
integer multiple of the entries of the identity matrix is that multiple of the identity. -/
theorem crossinglessHom_zsmul_cubeDelta (hX : X.numCrossings = 0) (so : LinearOrder X.State)
    (n : ℤ) :
    crossinglessHom hX hX so so
      (fun a c => n • cubeDelta (fun u => Cob3l.of (X.smoothing u)) a c) = n • 𝟙 _ := by
  unfold crossinglessHom
  refine Eq.trans (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_)
    (eqToHom_conj_zsmul_id _ _ n)
  refine ObjectProperty.hom_ext _ ?_
  refine Eq.trans (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_)
    (eqToHom_conj_zsmul_id _ _ n)
  ext j : 1
  change cubeMatrix (fun a c => n • cubeDelta (fun u => Cob3l.of (X.smoothing u)) a c)
    so X.numNegative j so X.numNegative j = n • 𝟙 _
  rw [← cubeMatrix_zsmul, cubeMatrix_cubeDelta]
  rfl

/-- The chain map with zero entries between the brackets of two diagrams without crossings is
zero. -/
theorem crossinglessHom_zero (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State) :
    crossinglessHom hX hY so so' (fun _ _ => 0) = 0 := by
  unfold crossinglessHom
  refine Eq.trans (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_) (eqToHom_conj_zero _ _)
  refine ObjectProperty.hom_ext _ ?_
  refine Eq.trans (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) ?_) (eqToHom_conj_zero _ _)
  ext j : 1
  exact cubeMatrix_zero (X := fun a => Cob3l.of (X.smoothing a))
    (Y := fun a => Cob3l.of (Y.smoothing a)) so X.numNegative j so' Y.numNegative j

/-- A chain map between the brackets of two diagrams without crossings whose entry is an
isomorphism of `Cob3l` is an isomorphism. -/
theorem isIso_crossinglessHom (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (m' : ∀ (a : Y.State) (a' : X.State), Cob3l.of (Y.smoothing a) ⟶ Cob3l.of (X.smoothing a'))
    (h : m (crossinglessState hX) (crossinglessState hY) ≫
      m' (crossinglessState hY) (crossinglessState hX) = 𝟙 _)
    (h' : m' (crossinglessState hY) (crossinglessState hX) ≫
      m (crossinglessState hX) (crossinglessState hY) = 𝟙 _) :
    IsIso (crossinglessHom hX hY so so' m) := by
  refine ⟨crossinglessHom hY hX so' so m', ?_, ?_⟩
  · rw [crossinglessHom_comp, ← one_smul ℤ (𝟙 _), ← crossinglessHom_zsmul_cubeDelta hX so 1]
    refine congrArg (crossinglessHom hX hX so so) (funext fun a => funext fun c => ?_)
    obtain rfl := state_eq_of_crossingless hX (crossinglessState hX) a
    obtain rfl := state_eq_of_crossingless hX (crossinglessState hX) c
    rw [h, cubeDelta_self, one_smul]
  · rw [crossinglessHom_comp, ← one_smul ℤ (𝟙 _), ← crossinglessHom_zsmul_cubeDelta hY so' 1]
    refine congrArg (crossinglessHom hY hY so' so') (funext fun a => funext fun c => ?_)
    obtain rfl := state_eq_of_crossingless hY (crossinglessState hY) a
    obtain rfl := state_eq_of_crossingless hY (crossinglessState hY) c
    rw [h', cubeDelta_self, one_smul]

/-- Two chain maps between the brackets of diagrams without crossings that have the same class
modulo homotopy have the same entries: these brackets are concentrated in one degree. -/
theorem eq_of_quotient_map_crossinglessHom_eq (hX : X.numCrossings = 0)
    (hY : Y.numCrossings = 0) (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    {m m' : ∀ (a : X.State) (a' : Y.State),
      Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    (h : (KomH.quotient (Mat_ (Cob3l s.length))).map (crossinglessHom hX hY so so' m) =
      (KomH.quotient (Mat_ (Cob3l s.length))).map (crossinglessHom hX hY so so' m'))
    (a : X.State) (a' : Y.State) : m a a' = m' a a' := by
  have hcard : ∀ {W : OrientedTangleDiagram s}, W.numCrossings = 0 →
      (Fintype.card W.Crossing : ℤ) = 0 := fun hW => by
    rw [Nat.cast_eq_zero, Fintype.card_eq_zero_iff]
    exact ⟨fun c => (Fin.cast hW c).elim0⟩
  unfold crossinglessHom at h
  have h0 := f_zero_eq_of_quotient_map_eq _ _
    (bracket_obj_of_isCommCube X
      ((isCommCube_of_crossingless hX).map_functor (Cob3l.quotient _)) inferInstance so)
    (bracket_obj_of_isCommCube Y
      ((isCommCube_of_crossingless hY).map_functor (Cob3l.quotient _)) inferInstance so')
    (isZero_cubeComplex_X _ _ _ _ _ 1 (Or.inr (by rw [hcard hX, X.numNegative_eq_zero hX]; simp)))
    (isZero_cubeComplex_X _ _ _ _ _ (-1) (Or.inl (by rw [Y.numNegative_eq_zero hY]; simp))) h
  have hpos : ∀ {W : OrientedTangleDiagram s}, W.numCrossings = 0 →
      0 < (cubeLayer W.Crossing W.numNegative 0).card := fun hW =>
    Finset.card_pos.2 ⟨crossinglessState hW, (mem_cubeLayer_of_crossingless hW _ 0).2 rfl⟩
  have h1 := congrFun (congrFun h0 ⟨0, hpos hX⟩) ⟨0, hpos hY⟩
  obtain rfl : a = cubeVertex so X.numNegative 0 ⟨0, hpos hX⟩ := state_eq_of_crossingless hX _ _
  obtain rfl : a' = cubeVertex so' Y.numNegative 0 ⟨0, hpos hY⟩ :=
    state_eq_of_crossingless hY _ _
  exact h1

end Crossingless

/-- For a link diagram without crossings, no nonzero multiple of the identity of its bracket is
null-homotopic. -/
theorem quotient_map_zsmul_id_ne_zero {X : OrientedTangleDiagram []} (hX : X.numCrossings = 0)
    (so : LinearOrder X.State) {n : ℤ} (hn : n ≠ 0) :
    (KomH.quotient (Mat_ (Cob3l 0))).map
        (n • 𝟙 ((toKob 0).obj (khovanovBracket X inferInstance so))) ≠
      (KomH.quotient (Mat_ (Cob3l 0))).map 0 := by
  intro h
  have h1 := eq_of_quotient_map_crossinglessHom_eq hX hX so so
    ((congrArg (KomH.quotient (Mat_ (Cob3l 0))).map
      (crossinglessHom_zsmul_cubeDelta hX so n)).trans (h.trans (congrArg
        (KomH.quotient (Mat_ (Cob3l 0))).map (crossinglessHom_zero hX hX so so).symm)))
    (crossinglessState hX) (crossinglessState hX)
  rw [cubeDelta_self] at h1
  exact hn ((Cob3l.zsmul_id_eq_zero_iff _ n).1 h1)

end BarNatan
