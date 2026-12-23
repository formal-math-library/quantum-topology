/-
The homotopy equivalences of degree zero between the brackets of the two sides of the first and
of the second Reidemeister move, given by their entries.
-/
import Canon.Lemmas.BarNatan.BracketHom
import Canon.Lemmas.BarNatan.KhovanovFunctor
import Canon.Lemmas.BarNatan.ModelMove
import Canon.Lemmas.BarNatan.ReidemeisterTwo
import Canon.Lemmas.BarNatan.WireAct

/-!
# The chain maps of the Reidemeister moves, locally

The invariance proof of the formal Khovanov bracket under the first and the second Reidemeister
move (Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Section 4.3) retracts the
cube of the diagram with crossings onto the smoothing of the diagram without crossings, by
explicit morphisms `F`, `G` and a homotopy.  This file records that these morphisms are of
degree `0`, the degree shifts of Section 6 of that paper being taken into account, and turns
them into homotopy equivalences of degree `0` between the brackets of the two sides of the
move, given by their entries, in both directions.

## Main definitions and results

* `BarNatan.CubePointRetract`: the data retracting a cube onto one object, entry by entry.
* `BarNatan.LocalRetract`: such data for the cube of an oriented tangle diagram and the
  smoothing of a diagram without crossings, of degree `0`.  The entries
  `BarNatan.LocalRetract.toEntry` of the retraction and `BarNatan.LocalRetract.fromEntry` of
  the inclusion commute with the differentials, are of degree `0`
  (`BarNatan.LocalRetract.toEntry_mem_homogeneous`,
  `BarNatan.LocalRetract.fromEntry_mem_homogeneous`) and give homotopy equivalences
  (`BarNatan.LocalRetract.isIso_quotient_map_bracketHom_toEntry`,
  `BarNatan.LocalRetract.isIso_quotient_map_bracketHom_fromEntry`).
* `BarNatan.nonempty_localRetract_kink`, `BarNatan.nonempty_localRetract_bigon`: the first and
  the second Reidemeister move.
* `BarNatan.OrientedTangleDiagram.induction_localMove`: case analysis on a local move between
  oriented tangle diagrams.
* `BarNatan.exists_comp_eq_id_of_homotopy`: a chain map out of the formal complex of a cube
  with no coordinates that has a right inverse up to homotopy has an entry with a right inverse.
* `BarNatan.exists_homotopy_of_isIso_quotient_map_bracketHom`: a chain map between two
  brackets, given by its entries, that is an isomorphism modulo homotopy has an inverse up to
  homotopy.

The statements are about entries, not about the structure `BarNatan.LocalEquiv` of
`Canon/BarNatan/MovieEntry.lean`, which this file does not import.
-/

open CategoryTheory

namespace BarNatan

section Bridge

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasZeroObject C]

omit [Limits.HasZeroObject C] in
/-- Two chain maps have the same class modulo homotopy exactly when they are homotopic. -/
theorem KomH.quotient_map_eq_iff {K L : Kom C} (f g : K ⟶ L) :
    (KomH.quotient C).map f = (KomH.quotient C).map g ↔ Nonempty (Homotopy f.hom g.hom) :=
  @CategoryTheory.Quotient.functor_map_eq_iff _ _ (Kom.homotopic C) Kom.congruence_homotopic _ _
    f g

omit [Limits.HasZeroObject C] in
/-- A chain map with an inverse up to homotopy is an isomorphism modulo homotopy. -/
theorem KomH.isIso_quotient_map {K L : Kom C} (f : K ⟶ L) (g : L ⟶ K)
    (h₁ : Homotopy (f.hom ≫ g.hom) (𝟙 K.obj)) (h₂ : Homotopy (g.hom ≫ f.hom) (𝟙 L.obj)) :
    IsIso ((KomH.quotient C).map f) :=
  ⟨(KomH.quotient C).map g, by
    rw [← Functor.map_comp, ← (KomH.quotient C).map_id, KomH.quotient_map_eq_iff]
    exact ⟨h₁⟩, by
    rw [← Functor.map_comp, ← (KomH.quotient C).map_id, KomH.quotient_map_eq_iff]
    exact ⟨h₂⟩⟩

omit [Limits.HasZeroObject C] in
/-- A chain map between two formal complexes whose underlying complexes are identified with
two complexes `A` and `B`, given by a chain map from `A` to `B` with an inverse up to
homotopy, is an isomorphism modulo homotopy. -/
theorem KomH.isIso_quotient_map_homMk {K L : Kom C} {A B : CochainComplex C ℤ}
    (eA : K.obj = A) (eB : L.obj = B) (c : A ⟶ B) (c' : B ⟶ A)
    (h₁ : Homotopy (c ≫ c') (𝟙 A)) (h₂ : Homotopy (c' ≫ c) (𝟙 B)) :
    IsIso ((KomH.quotient C).map
      (ObjectProperty.homMk (eqToHom eA ≫ c ≫ eqToHom eB.symm) : K ⟶ L)) := by
  subst eA eB
  refine KomH.isIso_quotient_map _ (ObjectProperty.homMk c') ?_ ?_
  · exact (Homotopy.ofEq (by simp)).trans h₁
  · exact (Homotopy.ofEq (by simp)).trans h₂

end Bridge

section BracketHom

variable {s : List Bool} (X Y : OrientedTangleDiagram s) (so : LinearOrder X.State)
  (so' : LinearOrder Y.State)
  (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))

/-- The chain map with the entries `m` between two brackets, when the entries commute with the
differentials and the square faces of the two cubes of cobordisms commute: the chain map
between the formal complexes of the two cubes with these entries. -/
theorem bracketHom_eq
    (h : IsCommCube X.cubeFreeMap ∧ IsCommCube Y.cubeFreeMap ∧ IsChainMap X Y m) :
    bracketHom X Y so so' m =
      eqToHom (toKob_obj_khovanovBracket_of_isCommCube X h.1 inferInstance so) ≫
        ObjectProperty.homMk
          (eqToHom (bracket_obj_of_isCommCube X (h.1.map_functor (Cob3l.quotient s.length))
              inferInstance so) ≫
            cubeComplexHom (h.1.map_functor (Cob3l.quotient s.length))
              (h.2.1.map_functor (Cob3l.quotient s.length)) inferInstance so X.numNegative
              inferInstance so' Y.numNegative m h.2.2 ≫
            eqToHom (bracket_obj_of_isCommCube Y (h.2.1.map_functor (Cob3l.quotient s.length))
              inferInstance so').symm) ≫
        eqToHom (toKob_obj_khovanovBracket_of_isCommCube Y h.2.1 inferInstance so').symm :=
  dif_pos h

/-- The chain map with the entries `m` between two brackets is an isomorphism modulo homotopy
as soon as the chain map between the formal complexes of the two cubes with these entries has
an inverse up to homotopy, given by entries `m'`. -/
theorem isIso_quotient_map_bracketHom
    (m' : ∀ (a' : Y.State) (a : X.State), Cob3l.of (Y.smoothing a') ⟶ Cob3l.of (X.smoothing a))
    (hX : IsCommCube X.cubeFreeMap) (hY : IsCommCube Y.cubeFreeMap) (hm : IsChainMap X Y m)
    (hm' : IsChainMap Y X m')
    (h₁ : Homotopy
      (cubeComplexHom (hX.map_functor (Cob3l.quotient s.length))
          (hY.map_functor (Cob3l.quotient s.length)) inferInstance so X.numNegative
          inferInstance so' Y.numNegative m hm ≫
        cubeComplexHom (hY.map_functor (Cob3l.quotient s.length))
          (hX.map_functor (Cob3l.quotient s.length)) inferInstance so' Y.numNegative
          inferInstance so X.numNegative m' hm') (𝟙 _))
    (h₂ : Homotopy
      (cubeComplexHom (hY.map_functor (Cob3l.quotient s.length))
          (hX.map_functor (Cob3l.quotient s.length)) inferInstance so' Y.numNegative
          inferInstance so X.numNegative m' hm' ≫
        cubeComplexHom (hX.map_functor (Cob3l.quotient s.length))
          (hY.map_functor (Cob3l.quotient s.length)) inferInstance so X.numNegative
          inferInstance so' Y.numNegative m hm) (𝟙 _)) :
    IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom X Y so so' m)) := by
  rw [bracketHom_eq X Y so so' m ⟨hX, hY, hm⟩, Functor.map_comp, Functor.map_comp, eqToHom_map,
    eqToHom_map]
  have key := KomH.isIso_quotient_map_homMk
    (bracket_obj_of_isCommCube X (hX.map_functor (Cob3l.quotient s.length)) inferInstance so)
    (bracket_obj_of_isCommCube Y (hY.map_functor (Cob3l.quotient s.length)) inferInstance so')
    _ _ h₁ h₂
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
    (@IsIso.comp_isIso _ _ _ _ _ _ _ key inferInstance)

end BracketHom

section Point

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Data retracting a cube onto one object**, entry by entry.  For a cube with edge maps `e`,
an order `lo` of its coordinates, an object `W` and a height `r`: morphisms `F t` from `W` to
the vertices, morphisms `G t` from the vertices to `W` and morphisms `k t t'` between the
vertices such that `F` and `G` vanish off the height `r`, `dF = 0`, `Gd = 0`, `GF = 1` and
`1 - FG = dk + kd`, where `d` denotes the signed edge maps.  These are the hypotheses of
`BarNatan.cubeRetract`. -/
structure CubePointRetract {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s') (lo : LinearOrder ι)
    (W : C) (r : ℕ) where
  /-- The inclusion of `W`. -/
  F : ∀ t, W ⟶ X t
  /-- The retraction onto `W`. -/
  G : ∀ t, X t ⟶ W
  /-- The homotopy. -/
  k : ∀ t t', X t ⟶ X t'
  F_zero : ∀ t, cubeHeight t ≠ r → F t = 0
  G_zero : ∀ t, cubeHeight t ≠ r → G t = 0
  F_comp_edge : ∀ t, cubeHeight t = r + 1 → ∑ t', F t' ≫ cubeEdge e lo t' t = 0
  edge_comp_G : ∀ t, cubeHeight t + 1 = r → ∑ t', cubeEdge e lo t t' ≫ G t' = 0
  F_comp_G : ∑ t, F t ≫ G t = 𝟙 W
  homotopy : ∀ s t, cubeHeight s = cubeHeight t → cubeDelta X s t =
    ∑ s', cubeEdge e lo s s' ≫ k s' t + ∑ t', k s t' ≫ cubeEdge e lo t' t + G s ≫ F t

/-- The data of invariance under the first Reidemeister move, first kind, retract the cube
onto the object at the height `0`. -/
def CubeRetractBot.toPoint {X : (Fin 1 → Bool) → C} {e : ∀ s s', X s ⟶ X s'} {W : C}
    (D : CubeRetractBot e W) (lo : LinearOrder (Fin 1)) : CubePointRetract e lo W 0 := by
  refine
    { F := cubeCol X ![false] D.F
      G := cubeRow X ![false] D.G
      k := cubeEntry X X ![true] ![false] D.k
      F_zero := ?_
      G_zero := ?_
      F_comp_edge := ?_
      edge_comp_G := ?_
      F_comp_G := ?_
      homotopy := ?_ }
  all_goals simp +decide only [forall_cube_one, sum_cube_one, cubeEntry, cubeCol, cubeRow,
    cubeDelta, cubeEdge_one, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id,
    Limits.zero_comp, Limits.comp_zero, add_zero, zero_add, and_true, true_and, false_imp_iff,
    forall_const]
  · exact D.F_comp_edge
  · exact D.F_comp_G
  · exact ⟨D.edge_comp_k.symm, D.k_comp_edge.symm⟩

/-- The data of invariance under the first Reidemeister move, second kind, retract the cube
onto the object at the height `1`. -/
def CubeRetractTop.toPoint {X : (Fin 1 → Bool) → C} {e : ∀ s s', X s ⟶ X s'} {W : C}
    (D : CubeRetractTop e W) (lo : LinearOrder (Fin 1)) : CubePointRetract e lo W 1 := by
  refine
    { F := cubeCol X ![true] D.F
      G := cubeRow X ![true] D.G
      k := cubeEntry X X ![true] ![false] D.k
      F_zero := ?_
      G_zero := ?_
      F_comp_edge := ?_
      edge_comp_G := ?_
      F_comp_G := ?_
      homotopy := ?_ }
  all_goals simp +decide only [forall_cube_one, sum_cube_one, cubeEntry, cubeCol, cubeRow,
    cubeDelta, cubeEdge_one, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id,
    Limits.zero_comp, Limits.comp_zero, add_zero, zero_add, and_true, true_and, false_imp_iff,
    forall_const]
  · exact D.edge_comp_G
  · exact D.F_comp_G
  · exact ⟨D.edge_comp_k.symm, D.k_comp_edge.symm⟩

/-- The data of invariance under the second Reidemeister move retract the cube onto the object
at the height `1`, for the standard order of the two coordinates. -/
def CubeRetractTwo.toPoint {X : (Fin 2 → Bool) → C} {e : ∀ s s', X s ⟶ X s'} {W : C}
    (D : CubeRetractTwo e W) : CubePointRetract e (inferInstance : LinearOrder (Fin 2)) W 1 := by
  refine
    { F := D.inclusion
      G := D.retraction
      k := D.homotopy
      F_zero := ?_
      G_zero := ?_
      F_comp_edge := ?_
      edge_comp_G := ?_
      F_comp_G := ?_
      homotopy := ?_ }
  all_goals simp +decide only [CubeRetractTwo.inclusion, CubeRetractTwo.retraction,
    CubeRetractTwo.homotopy, forall_cube_two, sum_cube_two, cubeEntry, cubeCol, cubeRow,
    cubeDelta, cubeEdge_two_bot_fst, cubeEdge_two_bot_snd, cubeEdge_two_top_fst,
    cubeEdge_two_top_snd, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id,
    Limits.zero_comp, Limits.comp_zero, add_zero, zero_add, and_true, true_and, false_imp_iff,
    forall_const]
  · rw [Preadditive.comp_neg, D.F_comp_edge, add_neg_cancel]
  · exact D.edge_comp_G
  · exact D.F_comp_G
  · refine ⟨D.edge_comp_k.symm, ⟨D.id₀₁.symm, D.zero₀₁.symm⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [← D.zero₁₀, Preadditive.neg_comp]
      abel
    · rw [← D.id₁₀, Preadditive.neg_comp]
      abel
    · rw [← D.l_comp_edge, Preadditive.comp_neg]
      abel

omit [DecidableEq ι] in
/-- A family of morphisms into a cube with a single non-zero member lies in a family of
subgroups as soon as that member does. -/
theorem cubeCol_mem {X : (ι → Bool) → C} {W : C} (w : ι → Bool) (f : W ⟶ X w)
    (S : ∀ t, AddSubgroup (W ⟶ X t)) (hf : f ∈ S w) (t : ι → Bool) : cubeCol X w f t ∈ S t := by
  unfold cubeCol
  split_ifs with h
  · subst h
    rw [eqToHom_refl, Category.comp_id]
    exact hf
  · exact zero_mem _

omit [DecidableEq ι] in
/-- A family of morphisms out of a cube with a single non-zero member lies in a family of
subgroups as soon as that member does. -/
theorem cubeRow_mem {X : (ι → Bool) → C} {W : C} (v : ι → Bool) (g : X v ⟶ W)
    (S : ∀ t, AddSubgroup (X t ⟶ W)) (hg : g ∈ S v) (t : ι → Bool) : cubeRow X v g t ∈ S t := by
  unfold cubeRow
  split_ifs with h
  · subst h
    rw [eqToHom_refl, Category.id_comp]
    exact hg
  · exact zero_mem _

end Point

section Retract

variable {s : List Bool}

/-- The numbers of positive and of negative crossings of an oriented tangle diagram add up to
the number of its crossings. -/
theorem OrientedTangleDiagram.numPositive_add_numNegative (L : OrientedTangleDiagram s) :
    L.numPositive + L.numNegative = L.numCrossings := by
  unfold OrientedTangleDiagram.numPositive OrientedTangleDiagram.numNegative
  have h : (Finset.univ.filter fun c => L.sign c = -1) =
      Finset.univ.filter fun c => ¬ L.sign c = 1 := by
    refine Finset.filter_congr fun c _ => ?_
    unfold OrientedTangleDiagram.sign
    split_ifs <;> simp
  rw [h, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- The degree shift of the smoothing of an oriented tangle diagram without crossings is
zero. -/
theorem LocalEquiv.grade_of_isEmpty (P : OrientedTangleDiagram s)
    [IsEmpty P.Crossing] (v : P.State) : LocalEquiv.grade P v = 0 := by
  have h0 : P.numCrossings = 0 := by
    by_contra h
    exact IsEmpty.false (⟨0, by omega⟩ : P.Crossing)
  have h := P.numPositive_add_numNegative
  unfold LocalEquiv.grade
  rw [cubeHeight_of_isEmpty]
  omega

/-- **Data retracting the bracket of a diagram onto the bracket of a diagram without
crossings**, in degree `0`.  For an oriented tangle diagram `L` and an oriented tangle diagram
`P` without crossings, with the same ends: data retracting the cube of `L`, its crossings being
ordered by their numbers, onto the smoothing of `P`, placed at a height `r`, such that the
square faces of the cube of `L` commute, the smoothing of `P` sits in the degree of the states
of height `r` of `L`, and the inclusion and the retraction are of degree `0`, the degree shifts
being taken into account. -/
structure LocalRetract (L P : OrientedTangleDiagram s) [IsEmpty P.Crossing] where
  /-- The state of the diagram without crossings. -/
  v₀ : P.State
  /-- The height of the states of `L` that the smoothing of `P` is compared with. -/
  r : ℕ
  /-- The inclusion of the smoothing of `P`, the retraction onto it, and the homotopy. -/
  data : CubePointRetract L.cubeEdgeMap inferInstance (Cob3l.of (P.smoothing v₀)) r
  comm : IsCommCube L.cubeFreeMap
  shift : (P.numNegative : ℤ) + r = L.numNegative
  F_degree : ∀ t, data.F t ∈ Cob3l.homogeneous (P.smoothing v₀) (L.smoothing t)
    (LocalEquiv.grade P v₀ - LocalEquiv.grade L t)
  G_degree : ∀ t, data.G t ∈ Cob3l.homogeneous (L.smoothing t) (P.smoothing v₀)
    (LocalEquiv.grade L t - LocalEquiv.grade P v₀)

namespace LocalRetract

variable {L P : OrientedTangleDiagram s} [IsEmpty P.Crossing] (D : LocalRetract L P)

omit [IsEmpty P.Crossing] in
/-- The square faces of the cube of a diagram without crossings commute. -/
theorem isCommCube_point [IsEmpty P.Crossing] : IsCommCube P.cubeFreeMap := by
  refine TangleDiagram.isCommCube_cubeFreeMap_of_numCrossings_le_one _ ?_
  by_contra h
  exact IsEmpty.false (⟨0, by omega⟩ : P.Crossing)

/-- The entries of the retraction of the bracket of `L` onto the bracket of `P`. -/
noncomputable def toEntry : ∀ (t : L.State) (u : P.State),
    Cob3l.of (L.smoothing t) ⟶ Cob3l.of (P.smoothing u) :=
  cubeToPoint (X₀ := fun u => Cob3l.of (P.smoothing u)) D.v₀ D.data.G

/-- The entries of the inclusion of the bracket of `P` into the bracket of `L`. -/
noncomputable def fromEntry : ∀ (u : P.State) (t : L.State),
    Cob3l.of (P.smoothing u) ⟶ Cob3l.of (L.smoothing t) :=
  cubeFromPoint (X₀ := fun u => Cob3l.of (P.smoothing u)) D.v₀ D.data.F

/-- The entry of the retraction at the state `v₀` is the morphism `G`. -/
theorem toEntry_self (t : L.State) : D.toEntry t D.v₀ = D.data.G t := by
  rw [toEntry, cubeToPoint_self]

/-- The entry of the inclusion at the state `v₀` is the morphism `F`. -/
theorem fromEntry_self (t : L.State) : D.fromEntry D.v₀ t = D.data.F t := by
  rw [fromEntry, cubeFromPoint_self]

/-- The entries of the retraction commute with the differentials. -/
theorem isChainMap_toEntry : IsChainMap L P D.toEntry := by
  intro j t ht u hu
  obtain rfl : u = D.v₀ := Subsingleton.elim _ _
  rw [mem_cubeLayer_of_isEmpty] at hu
  rw [mem_cubeLayer_iff] at ht
  have hE : ∀ u', D.toEntry t u' ≫ cubeEdge P.cubeEdgeMap inferInstance u' D.v₀ = 0 :=
    fun u' => by rw [cubeEdge_of_isEmpty, Limits.comp_zero]
  have h1 : cubeHeight t + 1 = D.r := by have := D.shift; omega
  rw [Finset.sum_congr rfl (fun u' _ => hE u'), Finset.sum_const_zero,
    Finset.sum_congr rfl (fun b _ => congrArg (_ ≫ ·) (D.toEntry_self b)),
    D.data.edge_comp_G t h1]

/-- The entries of the inclusion commute with the differentials. -/
theorem isChainMap_fromEntry : IsChainMap P L D.fromEntry := by
  intro j u hu t ht
  obtain rfl : u = D.v₀ := Subsingleton.elim _ _
  rw [mem_cubeLayer_of_isEmpty] at hu
  rw [mem_cubeLayer_iff] at ht
  have hE : ∀ u', cubeEdge P.cubeEdgeMap inferInstance D.v₀ u' ≫ D.fromEntry u' t = 0 :=
    fun u' => by rw [cubeEdge_of_isEmpty, Limits.zero_comp]
  have h1 : cubeHeight t = D.r + 1 := by have := D.shift; omega
  rw [Finset.sum_congr rfl (fun u' _ => hE u'), Finset.sum_const_zero,
    Finset.sum_congr rfl (fun b _ => congrArg (· ≫ _) (D.fromEntry_self b)),
    D.data.F_comp_edge t h1]

/-- The homotopy equivalence between the formal complexes of the cubes of `P` and of `L`. -/
noncomputable def homotopyEquiv (so : LinearOrder L.State) (so' : LinearOrder P.State) :=
  cubeRetract ((isCommCube_point (P := P)).map_functor (Cob3l.quotient s.length))
    (D.comm.map_functor (Cob3l.quotient s.length)) inferInstance so' P.numNegative inferInstance
    so L.numNegative D.v₀ D.r D.shift D.data.F D.data.G D.data.k D.data.F_zero D.data.G_zero
    D.data.F_comp_edge D.data.edge_comp_G D.data.F_comp_G D.data.homotopy

/-- The chain map of the retraction is the inverse of the homotopy equivalence. -/
theorem homotopyEquiv_inv (so : LinearOrder L.State) (so' : LinearOrder P.State) :
    cubeComplexHom (D.comm.map_functor (Cob3l.quotient s.length))
      ((isCommCube_point (P := P)).map_functor (Cob3l.quotient s.length)) inferInstance so
      L.numNegative inferInstance so' P.numNegative D.toEntry D.isChainMap_toEntry =
      (D.homotopyEquiv so so').inv :=
  rfl

/-- The chain map of the inclusion is the homotopy equivalence. -/
theorem homotopyEquiv_hom (so : LinearOrder L.State) (so' : LinearOrder P.State) :
    cubeComplexHom ((isCommCube_point (P := P)).map_functor (Cob3l.quotient s.length))
      (D.comm.map_functor (Cob3l.quotient s.length)) inferInstance so' P.numNegative
      inferInstance so L.numNegative D.fromEntry D.isChainMap_fromEntry =
      (D.homotopyEquiv so so').hom :=
  rfl

/-- The entries of the retraction of the bracket of `L` onto the bracket of `P` are of degree
`0`, the degree shifts being taken into account. -/
theorem toEntry_mem_homogeneous (t : L.State) (u : P.State) :
    D.toEntry t u ∈ Cob3l.homogeneous (L.smoothing t) (P.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade P u) := by
  obtain rfl : u = D.v₀ := Subsingleton.elim _ _
  rw [toEntry_self]
  exact D.G_degree t

/-- The entries of the inclusion of the bracket of `P` into the bracket of `L` are of degree
`0`, the degree shifts being taken into account. -/
theorem fromEntry_mem_homogeneous (u : P.State) (t : L.State) :
    D.fromEntry u t ∈ Cob3l.homogeneous (P.smoothing u) (L.smoothing t)
      (LocalEquiv.grade P u - LocalEquiv.grade L t) := by
  obtain rfl : u = D.v₀ := Subsingleton.elim _ _
  rw [fromEntry_self]
  exact D.F_degree t

/-- **The retraction of the bracket of `L` onto the bracket of `P`** is a homotopy
equivalence, for all orders of the states. -/
theorem isIso_quotient_map_bracketHom_toEntry (so : LinearOrder L.State)
    (so' : LinearOrder P.State) :
    IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L P so so' D.toEntry)) :=
  isIso_quotient_map_bracketHom L P so so' D.toEntry D.fromEntry D.comm isCommCube_point
    D.isChainMap_toEntry D.isChainMap_fromEntry
    ((Homotopy.ofEq (by rw [homotopyEquiv_inv, homotopyEquiv_hom])).trans
      (D.homotopyEquiv so so').homotopyInvHomId)
    ((Homotopy.ofEq (by rw [homotopyEquiv_inv, homotopyEquiv_hom])).trans
      (D.homotopyEquiv so so').homotopyHomInvId)

/-- **The inclusion of the bracket of `P` into the bracket of `L`** is a homotopy equivalence,
for all orders of the states. -/
theorem isIso_quotient_map_bracketHom_fromEntry (so' : LinearOrder P.State)
    (so : LinearOrder L.State) :
    IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom P L so' so D.fromEntry)) :=
  isIso_quotient_map_bracketHom P L so' so D.fromEntry D.toEntry isCommCube_point D.comm
    D.isChainMap_fromEntry D.isChainMap_toEntry
    ((Homotopy.ofEq (by rw [homotopyEquiv_inv, homotopyEquiv_hom])).trans
      (D.homotopyEquiv so so').homotopyHomInvId)
    ((Homotopy.ofEq (by rw [homotopyEquiv_inv, homotopyEquiv_hom])).trans
      (D.homotopyEquiv so so').homotopyInvHomId)

end LocalRetract

end Retract

section Moves

open TangleDiagram

/-- A cobordism of degree `d` is homogeneous of degree `d`. -/
theorem Cob3l.homMk_mem_homogeneous_of_eq {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O')
    {d : ℤ} (h : C.degree = d) : Cob3l.homMk C ∈ Cob3l.homogeneous O O' d :=
  h ▸ Cob3l.homMk_mem_homogeneous C

/-- The degree shift of a state, from its height and the numbers of positive and of negative
crossings. -/
theorem LocalEquiv.grade_eq {s : List Bool} (L : OrientedTangleDiagram s)
    (t : L.State) {h p n : ℕ} (hh : cubeHeight t = h) (hp : L.numPositive = p)
    (hn : L.numNegative = n) : LocalEquiv.grade L t = h + p - 2 * n := by
  unfold LocalEquiv.grade
  rw [hh, hp, hn]

/-- However the strand of a kink is directed, its crossing is negative for the kink whose
`1`-smoothing has a loop and positive for the other kink. -/
theorem OrientedTangleDiagram.numPositive_of_kink {a c : Bool} (b : Bool)
    (L : OrientedTangleDiagram [a, c]) (hL : L.toTangleDiagram = TangleDiagram.kink b) :
    L.numPositive = if b then 0 else 1 := by
  have h := L.numPositive_add_numNegative
  have hc : L.numCrossings = 1 := congrArg TangleDiagram.numCrossings hL
  rw [OrientedTangleDiagram.numNegative_of_kink b L hL, hc] at h
  cases b <;> simp at h ⊢ <;> omega

/-- However the two strands of a bigon are directed, exactly one of its two crossings is
positive. -/
theorem OrientedTangleDiagram.numPositive_of_bigon {a b c d : Bool}
    (L : OrientedTangleDiagram [a, b, c, d]) (hL : L.toTangleDiagram = TangleDiagram.bigon) :
    L.numPositive = 1 := by
  have h := L.numPositive_add_numNegative
  have hc : L.numCrossings = 2 := congrArg TangleDiagram.numCrossings hL
  rw [OrientedTangleDiagram.numNegative_of_bigon L hL, hc] at h
  omega

/-- The degrees of the cobordisms of the first Reidemeister move, for the kink whose
`0`-smoothing has a loop. -/
theorem kink_false_degree :
    (kinkSheet strandSmoothing (kinkLoop false) false 1).degree = -1 ∧
    (kinkSheet strandSmoothing (kinkLoop false) true 0).degree = -1 ∧
    (kinkSheet (kinkLoop false) strandSmoothing false 0).degree = 1 := by
  decide +kernel

/-- The degrees of the cobordisms of the first Reidemeister move, for the kink whose
`1`-smoothing has a loop. -/
theorem kink_true_degree :
    (kinkSheet strandSmoothing (kinkLoop true) false 0).degree = 1 ∧
    (kinkSheet (kinkLoop true) strandSmoothing false 1).degree = -1 ∧
    (kinkSheet (kinkLoop true) strandSmoothing true 0).degree = -1 := by
  decide +kernel

/-- The morphisms of the second Reidemeister move between the parallel strands and the smoothings
of height `1` of the bigon are homogeneous of degree `0`. -/
theorem bigonRetract_mem_homogeneous :
    bigonRetract.F₀₁ ∈ Cob3l.homogeneous (parallel.smoothing ![])
        (bigon.smoothing ![false, true]) 0 ∧
      bigonRetract.F₁₀ ∈ Cob3l.homogeneous (parallel.smoothing ![])
        (bigon.smoothing ![true, false]) 0 ∧
      bigonRetract.G₀₁ ∈ Cob3l.homogeneous (bigon.smoothing ![false, true])
        (parallel.smoothing ![]) 0 ∧
      bigonRetract.G₁₀ ∈ Cob3l.homogeneous (bigon.smoothing ![true, false])
        (parallel.smoothing ![]) 0 := by
  have := isEmpty_loop_bigon ![false, true] (by decide)
  have h : ∀ q, (parallel.smoothing ![]).pair q = (bigon.smoothing ![false, true]).pair q :=
    fun q => (parallel_pair q).trans (bigon_pair_01 q).symm
  have hF := Cob3l.homMk_mem_homogeneous_of_eq _ (CobCube.disks_compSearch_disks h).1
  have hG := Cob3l.homMk_mem_homogeneous_of_eq _
    (CobCube.disks_compSearch_disks fun q => (h q).symm).1
  have hF' := Cob3l.comp_mem_homogeneous hF (Cob3l.comp_mem_homogeneous
    (Cob3l.homMk_mem_homogeneous_of_eq _
      (bigonCube_hasCircle.degree ![false, true] ![true, true] (by decide)))
    (Cob3l.homMk_mem_homogeneous_of_eq _ bigonCube_hasCircle.degree_disks_eq_one.2))
  have hG' := Cob3l.comp_mem_homogeneous (Cob3l.homMk_mem_homogeneous_of_eq _
    bigonCube_hasCircle.degree_disks_eq_one.1) (Cob3l.comp_mem_homogeneous
      (Cob3l.homMk_mem_homogeneous_of_eq _
        (bigonCube_hasCircle.degree ![false, false] ![false, true] (by decide))) hG)
  exact ⟨hF, hF', hG, neg_mem hG'⟩

/-- The heights of the states of a cube with one coordinate. -/
theorem cubeHeight_cube_one :
    cubeHeight (![false] : Fin 1 → Bool) = 0 ∧ cubeHeight (![true] : Fin 1 → Bool) = 1 := by
  decide

/-- The heights of the two middle states of a cube with two coordinates. -/
theorem cubeHeight_cube_two :
    cubeHeight (![false, true] : Fin 2 → Bool) = 1 ∧
      cubeHeight (![true, false] : Fin 2 → Bool) = 1 := by
  decide


/-- **The first Reidemeister move in degree `0`.**  The bracket of an oriented strand with a
curl retracts onto the bracket of the strand, by the morphisms of the invariance proof, which
are of degree `0`. -/
theorem nonempty_localRetract_kink {a c : Bool} (b : Bool) (L P : OrientedTangleDiagram [a, c])
    [IsEmpty P.Crossing] (hL : L.toTangleDiagram = kink b) (hP : P.toTangleDiagram = strand) :
    Nonempty (LocalRetract L P) := by
  have hn := OrientedTangleDiagram.numNegative_of_kink b L hL
  have hp := OrientedTangleDiagram.numPositive_of_kink b L hL
  have hn' := OrientedTangleDiagram.numNegative_eq_zero P
    (congrArg TangleDiagram.numCrossings hP)
  have hg := LocalEquiv.grade_of_isEmpty P
  have hc : IsCommCube L.cubeFreeMap :=
    TangleDiagram.isCommCube_cubeFreeMap_of_numCrossings_le_one _
      (le_of_eq (congrArg TangleDiagram.numCrossings hL))
  obtain ⟨T, st, h1, h2, h3, lf, hlf⟩ := L
  obtain ⟨T', st', h1', h2', h3', lf', hlf'⟩ := P
  subst hL hP
  cases b
  · let L : OrientedTangleDiagram [a, c] := ⟨kink false, st, h1, h2, h3, lf, hlf⟩
    let P : OrientedTangleDiagram [a, c] := ⟨strand, st', h1', h2', h3', lf', hlf'⟩
    have hgL : LocalEquiv.grade L ![false] = (0 : ℕ) + (1 : ℕ) - 2 * (0 : ℕ) :=
      LocalEquiv.grade_eq L ![false] cubeHeight_cube_one.1 hp hn
    have hgP : LocalEquiv.grade P ![] = 0 := hg _
    obtain ⟨D0, hF, hG⟩ : ∃ D0 : CubePointRetract
        (X := fun t => Cob3l.of ((kink false).smoothing t)) (kink false).cubeEdgeMap
        (inferInstance : LinearOrder (Fin 1)) (Cob3l.of strandSmoothing) 0,
        D0.F = cubeCol _ ![false] kinkRetractBot.F ∧
          D0.G = cubeRow _ ![false] kinkRetractBot.G :=
      ⟨kinkRetractBot.toPoint inferInstance, rfl, rfl⟩
    have hFm : kinkRetractBot.F ∈ Cob3l.homogeneous strandSmoothing (kinkLoop false)
        (LocalEquiv.grade P ![] - LocalEquiv.grade L ![false]) := by
      rw [hgP, hgL]
      exact sub_mem (Cob3l.homMk_mem_homogeneous_of_eq _ kink_false_degree.1)
        (Cob3l.homMk_mem_homogeneous_of_eq _ kink_false_degree.2.1)
    have hGm : kinkRetractBot.G ∈ Cob3l.homogeneous (kinkLoop false) strandSmoothing
        (LocalEquiv.grade L ![false] - LocalEquiv.grade P ![]) := by
      rw [hgP, hgL]
      exact Cob3l.homMk_mem_homogeneous_of_eq _ kink_false_degree.2.2
    refine ⟨LocalRetract.mk (L := L) (P := P) (![] : Fin 0 → Bool) 0 D0 hc
      (by rw [hn, hn']; rfl) ?_ ?_⟩
    · rw [hF]
      exact cubeCol_mem ![false] kinkRetractBot.F
        (fun t => Cob3l.homogeneous strandSmoothing ((kink false).smoothing t)
          (LocalEquiv.grade P ![] - LocalEquiv.grade L t)) hFm
    · rw [hG]
      exact cubeRow_mem ![false] kinkRetractBot.G
        (fun t => Cob3l.homogeneous ((kink false).smoothing t) strandSmoothing
          (LocalEquiv.grade L t - LocalEquiv.grade P ![])) hGm
  · let L : OrientedTangleDiagram [a, c] := ⟨kink true, st, h1, h2, h3, lf, hlf⟩
    let P : OrientedTangleDiagram [a, c] := ⟨strand, st', h1', h2', h3', lf', hlf'⟩
    have hgL : LocalEquiv.grade L ![true] = (1 : ℕ) + (0 : ℕ) - 2 * (1 : ℕ) :=
      LocalEquiv.grade_eq L ![true] cubeHeight_cube_one.2 hp hn
    have hgP : LocalEquiv.grade P ![] = 0 := hg _
    obtain ⟨D0, hF, hG⟩ : ∃ D0 : CubePointRetract
        (X := fun t => Cob3l.of ((kink true).smoothing t)) (kink true).cubeEdgeMap
        (inferInstance : LinearOrder (Fin 1)) (Cob3l.of strandSmoothing) 1,
        D0.F = cubeCol _ ![true] kinkRetractTop.F ∧
          D0.G = cubeRow _ ![true] kinkRetractTop.G :=
      ⟨kinkRetractTop.toPoint inferInstance, rfl, rfl⟩
    have hFm : kinkRetractTop.F ∈ Cob3l.homogeneous strandSmoothing (kinkLoop true)
        (LocalEquiv.grade P ![] - LocalEquiv.grade L ![true]) := by
      rw [hgP, hgL]
      exact Cob3l.homMk_mem_homogeneous_of_eq _ kink_true_degree.1
    have hGm : kinkRetractTop.G ∈ Cob3l.homogeneous (kinkLoop true) strandSmoothing
        (LocalEquiv.grade L ![true] - LocalEquiv.grade P ![]) := by
      rw [hgP, hgL]
      exact sub_mem (Cob3l.homMk_mem_homogeneous_of_eq _ kink_true_degree.2.1)
        (Cob3l.homMk_mem_homogeneous_of_eq _ kink_true_degree.2.2)
    refine ⟨LocalRetract.mk (L := L) (P := P) (![] : Fin 0 → Bool) 1 D0 hc
      (by rw [hn, hn']; rfl) ?_ ?_⟩
    · rw [hF]
      exact cubeCol_mem ![true] kinkRetractTop.F
        (fun t => Cob3l.homogeneous strandSmoothing ((kink true).smoothing t)
          (LocalEquiv.grade P ![] - LocalEquiv.grade L t)) hFm
    · rw [hG]
      exact cubeRow_mem ![true] kinkRetractTop.G
        (fun t => Cob3l.homogeneous ((kink true).smoothing t) strandSmoothing
          (LocalEquiv.grade L t - LocalEquiv.grade P ![])) hGm

/-- **The second Reidemeister move in degree `0`.**  The bracket of two oriented strands of
which one passes over the other and back retracts onto the bracket of the two strands apart,
by the morphisms of the invariance proof, which are of degree `0`. -/
theorem nonempty_localRetract_bigon {a b c d : Bool} (L P : OrientedTangleDiagram [a, b, c, d])
    [IsEmpty P.Crossing] (hL : L.toTangleDiagram = bigon) (hP : P.toTangleDiagram = parallel) :
    Nonempty (LocalRetract L P) := by
  have hn := OrientedTangleDiagram.numNegative_of_bigon L hL
  have hp := OrientedTangleDiagram.numPositive_of_bigon L hL
  have hn' := OrientedTangleDiagram.numNegative_eq_zero P
    (congrArg TangleDiagram.numCrossings hP)
  have hg := LocalEquiv.grade_of_isEmpty P
  have hc : IsCommCube L.cubeFreeMap := by
    obtain ⟨t, ht⟩ := ArcDiagram.IsDrawable.exists_isCheckerboard L.planar fun _ => ⟨2, rfl⟩
    exact L.isCommCube_cubeFreeMap ht L.hasComposedArcs
  obtain ⟨T, st, h1, h2, h3, lf, hlf⟩ := L
  obtain ⟨T', st', h1', h2', h3', lf', hlf'⟩ := P
  subst hL hP
  let L : OrientedTangleDiagram [a, b, c, d] := ⟨bigon, st, h1, h2, h3, lf, hlf⟩
  let P : OrientedTangleDiagram [a, b, c, d] := ⟨parallel, st', h1', h2', h3', lf', hlf'⟩
  have hgL₁ : LocalEquiv.grade L ![false, true] = (1 : ℕ) + (1 : ℕ) - 2 * (1 : ℕ) :=
    LocalEquiv.grade_eq L ![false, true] cubeHeight_cube_two.1 hp hn
  have hgL₂ : LocalEquiv.grade L ![true, false] = (1 : ℕ) + (1 : ℕ) - 2 * (1 : ℕ) :=
    LocalEquiv.grade_eq L ![true, false] cubeHeight_cube_two.2 hp hn
  have hgP : LocalEquiv.grade P ![] = 0 := hg _
  obtain ⟨D0, hF, hG⟩ : ∃ D0 : CubePointRetract
      (X := fun t => Cob3l.of (bigon.smoothing t)) bigon.cubeEdgeMap
      (inferInstance : LinearOrder (Fin 2)) (Cob3l.of (parallel.smoothing ![])) 1,
      D0.F = bigonRetract.inclusion ∧ D0.G = bigonRetract.retraction :=
    ⟨bigonRetract.toPoint, rfl, rfl⟩
  have hF₁ : bigonRetract.F₀₁ ∈ Cob3l.homogeneous (parallel.smoothing ![])
      (bigon.smoothing ![false, true])
      (LocalEquiv.grade P ![] - LocalEquiv.grade L ![false, true]) := by
    rw [hgP, hgL₁]
    exact bigonRetract_mem_homogeneous.1
  have hF₂ : bigonRetract.F₁₀ ∈ Cob3l.homogeneous (parallel.smoothing ![])
      (bigon.smoothing ![true, false])
      (LocalEquiv.grade P ![] - LocalEquiv.grade L ![true, false]) := by
    rw [hgP, hgL₂]
    exact bigonRetract_mem_homogeneous.2.1
  have hG₁ : bigonRetract.G₀₁ ∈ Cob3l.homogeneous (bigon.smoothing ![false, true])
      (parallel.smoothing ![])
      (LocalEquiv.grade L ![false, true] - LocalEquiv.grade P ![]) := by
    rw [hgP, hgL₁]
    exact bigonRetract_mem_homogeneous.2.2.1
  have hG₂ : bigonRetract.G₁₀ ∈ Cob3l.homogeneous (bigon.smoothing ![true, false])
      (parallel.smoothing ![])
      (LocalEquiv.grade L ![true, false] - LocalEquiv.grade P ![]) := by
    rw [hgP, hgL₂]
    exact bigonRetract_mem_homogeneous.2.2.2
  refine ⟨LocalRetract.mk (L := L) (P := P) (![] : Fin 0 → Bool) 1 D0 hc
    (by rw [hn, hn']; rfl) ?_ ?_⟩
  · rw [hF]
    intro t
    exact add_mem
      (cubeCol_mem ![false, true] bigonRetract.F₀₁
        (fun t => Cob3l.homogeneous (parallel.smoothing ![]) (bigon.smoothing t)
          (LocalEquiv.grade P ![] - LocalEquiv.grade L t)) hF₁ t)
      (cubeCol_mem ![true, false] bigonRetract.F₁₀
        (fun t => Cob3l.homogeneous (parallel.smoothing ![]) (bigon.smoothing t)
          (LocalEquiv.grade P ![] - LocalEquiv.grade L t)) hF₂ t)
  · rw [hG]
    intro t
    exact add_mem
      (cubeRow_mem ![false, true] bigonRetract.G₀₁
        (fun t => Cob3l.homogeneous (bigon.smoothing t) (parallel.smoothing ![])
          (LocalEquiv.grade L t - LocalEquiv.grade P ![])) hG₁ t)
      (cubeRow_mem ![true, false] bigonRetract.G₁₀
        (fun t => Cob3l.homogeneous (bigon.smoothing t) (parallel.smoothing ![])
          (LocalEquiv.grade L t - LocalEquiv.grade P ![])) hG₂ t)

end Moves

section Main

open TangleDiagram

/-- A tangle diagram whose number of crossings is zero has no crossings. -/
theorem TangleDiagram.isEmpty_crossing {k : ℕ} (T : TangleDiagram k) (h : T.numCrossings = 0) :
    IsEmpty T.Crossing :=
  ⟨fun x => Nat.not_lt_zero _ (lt_of_lt_of_eq x.2 h)⟩

/-- **Case analysis on a Reidemeister move between oriented tangle diagrams.**  A property of
pairs of oriented tangle diagrams with the same ends holds for the two sides of every
Reidemeister move in its local form as soon as it holds for a strand with a curl and the
strand, for two strands of which one passes over the other and back and the two strands
apart, and for the two triangles of the third move. -/
theorem OrientedTangleDiagram.induction_localMove
    {motive : ∀ {s : List Bool}, OrientedTangleDiagram s → OrientedTangleDiagram s → Prop}
    (h1 : ∀ {a c : Bool} (b : Bool) (L L' : OrientedTangleDiagram [a, c]),
      L.toTangleDiagram = TangleDiagram.kink b → L'.toTangleDiagram = TangleDiagram.strand →
      motive L L')
    (h2 : ∀ {a b c d : Bool} (L L' : OrientedTangleDiagram [a, b, c, d]),
      L.toTangleDiagram = TangleDiagram.bigon → L'.toTangleDiagram = TangleDiagram.parallel →
      motive L L')
    (h3 : ∀ {a b c d e f : Bool} (L L' : OrientedTangleDiagram [a, b, c, d, e, f])
      (p : Equiv.Perm (Fin 3)), L.toTangleDiagram = TangleDiagram.triangle p →
      L'.toTangleDiagram = TangleDiagram.triangle' p → motive L L')
    {s : List Bool} (L L' : OrientedTangleDiagram s)
    (h : TangleDiagram.ModelMove L.toTangleDiagram L'.toTangleDiagram) : motive L L' := by
  have key : ∀ {k : ℕ} {A B : TangleDiagram k}, TangleDiagram.ModelMove A B →
      ∀ (s : List Bool) (_ : s.length = k) (L L' : OrientedTangleDiagram s),
        HEq L.toTangleDiagram A → HEq L'.toTangleDiagram B → motive L L' := by
    intro k A B hAB
    cases hAB with
    | r1 b =>
      intro s hk L L' hL hL'
      obtain ⟨a, c, rfl⟩ : ∃ a c, s = [a, c] := by
        rcases s with _ | ⟨a, _ | ⟨c, _ | ⟨x, s⟩⟩⟩ <;> simp at hk
        exact ⟨a, c, rfl⟩
      exact h1 b L L' (eq_of_heq hL) (eq_of_heq hL')
    | r2 =>
      intro s hk L L' hL hL'
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, s = [a, b, c, d] := by
        rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨x, s⟩⟩⟩⟩⟩ <;> simp at hk
        exact ⟨a, b, c, d, rfl⟩
      exact h2 L L' (eq_of_heq hL) (eq_of_heq hL')
    | r3 p =>
      intro s hk L L' hL hL'
      obtain ⟨a, b, c, d, e, f, rfl⟩ : ∃ a b c d e f, s = [a, b, c, d, e, f] := by
        rcases s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨x, s⟩⟩⟩⟩⟩⟩⟩ <;>
          simp at hk
        exact ⟨a, b, c, d, e, f, rfl⟩
      exact h3 L L' p (eq_of_heq hL) (eq_of_heq hL')
  exact key h s rfl L L' HEq.rfl HEq.rfl

end Main

section PointComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] [IsEmpty ι₀]
  {ι₁ : Type} [Fintype ι₁] [DecidableEq ι₁] [IsEmpty ι₁]
  {X₀ : (ι₀ → Bool) → C} {e₀ : ∀ s s', X₀ s ⟶ X₀ s'} (he₀ : IsCommCube e₀)
  {X₁ : (ι₁ → Bool) → C} {e₁ : ∀ s s', X₁ s ⟶ X₁ s'} (he₁ : IsCommCube e₁)
  (lo₀ : LinearOrder ι₀) (so₀ : LinearOrder (ι₀ → Bool)) (shift₀ : ℤ)
  (lo₁ : LinearOrder ι₁) (so₁ : LinearOrder (ι₁ → Bool)) (shift₁ : ℤ)

omit [Fintype ι₁] [DecidableEq ι₁] [IsEmpty ι₁] [Preadditive C] in
/-- An entry into the object at a vertex of a cube with no coordinates, read at another name
of that vertex. -/
theorem comp_eqToHom_of_isEmpty {W : C} (m : ∀ t, W ⟶ X₁ t) {v t : ι₁ → Bool} (h : v = t) :
    m v ≫ eqToHom (congrArg X₁ h) = m t := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- **A chain map out of the formal complex of a cube with no coordinates that has a right
inverse up to homotopy has an entry with a right inverse.**  Let `f` be a chain map between
the formal complexes of two cubes with no coordinates, with objects `X₀ v₀` and `X₁ v₁`, that
is the matrix of the entries `m` in the degree of `X₀ v₀`, and let `f ≫ g` be homotopic to the
identity.  Then `m v₀ v₁` followed by some morphism is the identity of `X₀ v₀`. -/
theorem exists_comp_eq_id_of_homotopy
    (f : cubeComplex e₀ he₀ lo₀ so₀ shift₀ ⟶ cubeComplex e₁ he₁ lo₁ so₁ shift₁)
    (g : cubeComplex e₁ he₁ lo₁ so₁ shift₁ ⟶ cubeComplex e₀ he₀ lo₀ so₀ shift₀)
    (H : Homotopy (f ≫ g) (𝟙 _)) (m : ∀ s t, X₀ s ⟶ X₁ t)
    (hf : f.f (-shift₀) = cubeMatrix m so₀ shift₀ (-shift₀) so₁ shift₁ (-shift₀))
    (v₀ : ι₀ → Bool) (v₁ : ι₁ → Bool) : ∃ b : X₁ v₁ ⟶ X₀ v₀, m v₀ v₁ ≫ b = 𝟙 (X₀ v₀) := by
  have hZ : ∀ j : ℤ, j ≠ -shift₀ →
      Limits.IsZero ((cubeComplex e₀ he₀ lo₀ so₀ shift₀).X j) := fun j hj =>
    isZero_cubeComplex_X e₀ he₀ lo₀ so₀ shift₀ j (by
      rw [Fintype.card_eq_zero, Nat.cast_zero]
      omega)
  have h1 : (ComplexShape.up ℤ).Rel (-shift₀) (-shift₀ + 1) := rfl
  have h2 : (ComplexShape.up ℤ).Rel (-shift₀ - 1) (-shift₀) := by simp
  have hcomm := H.comm (-shift₀)
  rw [dNext_eq _ h1, prevD_eq _ h2, (hZ (-shift₀ + 1) (by omega)).eq_of_tgt
    ((cubeComplex e₀ he₀ lo₀ so₀ shift₀).d (-shift₀) (-shift₀ + 1)) 0,
    (hZ (-shift₀ - 1) (by omega)).eq_of_tgt (H.hom (-shift₀) (-shift₀ - 1)) 0,
    Limits.zero_comp, Limits.zero_comp, zero_add, zero_add, HomologicalComplex.comp_f,
    HomologicalComplex.id_f, hf] at hcomm
  have hv₀ : v₀ ∈ cubeLayer ι₀ shift₀ (-shift₀) := by
    rw [mem_cubeLayer_of_isEmpty]
    omega
  obtain ⟨a₀⟩ : Nonempty (Fin (cubeLayer ι₀ shift₀ (-shift₀)).card) :=
    ⟨⟨0, Finset.card_pos.2 ⟨v₀, hv₀⟩⟩⟩
  have hentry := congrFun (congrFun hcomm a₀) a₀
  have hid : (𝟙 ((cubeComplex e₀ he₀ lo₀ so₀ shift₀).X (-shift₀)) :
      Mat_.Hom (cubeObj X₀ so₀ shift₀ (-shift₀)) (cubeObj X₀ so₀ shift₀ (-shift₀))) a₀ a₀ =
      𝟙 (X₀ (cubeVertex so₀ shift₀ (-shift₀) a₀)) :=
    Mat_.id_apply_self (cubeObj X₀ so₀ shift₀ (-shift₀)) a₀
  rw [hid] at hentry
  obtain ⟨G, hG⟩ : ∃ G : ∀ b : Fin (cubeLayer ι₁ shift₁ (-shift₀)).card,
      X₁ (cubeVertex so₁ shift₁ (-shift₀) b) ⟶ X₀ (cubeVertex so₀ shift₀ (-shift₀) a₀),
      ∀ b, G b = g.f (-shift₀) b a₀ := ⟨fun b => g.f (-shift₀) b a₀, fun _ => rfl⟩
  replace hentry : ∑ b : Fin (cubeLayer ι₁ shift₁ (-shift₀)).card,
      m (cubeVertex so₀ shift₀ (-shift₀) a₀) (cubeVertex so₁ shift₁ (-shift₀) b) ≫ G b =
        𝟙 (X₀ (cubeVertex so₀ shift₀ (-shift₀) a₀)) :=
    (Finset.sum_congr rfl fun b _ => by rw [hG]; rfl).trans hentry
  have aux : ∀ (w : ι₀ → Bool) (_ : w = v₀) (b' : X₁ v₁ ⟶ X₀ w)
      (_ : m w v₁ ≫ b' = 𝟙 (X₀ w)), ∃ b : X₁ v₁ ⟶ X₀ v₀, m v₀ v₁ ≫ b = 𝟙 (X₀ v₀) := by
    intro w hw b' hb'
    subst hw
    exact ⟨b', hb'⟩
  refine aux (cubeVertex so₀ shift₀ (-shift₀) a₀) (Subsingleton.elim _ _)
    (∑ b : Fin (cubeLayer ι₁ shift₁ (-shift₀)).card,
      eqToHom (congrArg X₁ (Subsingleton.elim v₁ (cubeVertex so₁ shift₁ (-shift₀) b))) ≫ G b) ?_
  rw [Preadditive.comp_sum, ← hentry]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Category.assoc, comp_eqToHom_of_isEmpty (fun t => m _ t) (Subsingleton.elim v₁ _)]

end PointComplex

section Inverse

universe v u

/-- A chain map between two formal complexes whose underlying complexes are identified with two
complexes `A` and `B`, given by a chain map `c` from `A` to `B`, is an isomorphism modulo
homotopy only if `c` has an inverse up to homotopy. -/
theorem KomH.exists_homotopy_of_isIso_quotient_map_homMk {C : Type u} [Category.{v} C]
    [Preadditive C] [Limits.HasZeroObject C] {K L : Kom C} {A B : CochainComplex C ℤ}
    (eA : K.obj = A) (eB : L.obj = B) (c : A ⟶ B)
    (h : IsIso ((KomH.quotient C).map
      (ObjectProperty.homMk (eqToHom eA ≫ c ≫ eqToHom eB.symm) : K ⟶ L))) :
    ∃ g : B ⟶ A, Nonempty (Homotopy (c ≫ g) (𝟙 A)) ∧ Nonempty (Homotopy (g ≫ c) (𝟙 B)) := by
  subst eA eB
  obtain ⟨g', hg₁, hg₂⟩ := h.out
  obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.full_functor (Kom.homotopic C)).map_surjective
    (X := L) (Y := K) g'
  have h₁ : (KomH.quotient C).map
      ((ObjectProperty.homMk (eqToHom rfl ≫ c ≫ eqToHom rfl) : K ⟶ L) ≫ g) =
      (KomH.quotient C).map (𝟙 K) := by
    rw [Functor.map_comp, (KomH.quotient C).map_id]
    exact hg₁
  have h₂ : (KomH.quotient C).map
      (g ≫ (ObjectProperty.homMk (eqToHom rfl ≫ c ≫ eqToHom rfl) : K ⟶ L)) =
      (KomH.quotient C).map (𝟙 L) := by
    rw [Functor.map_comp, (KomH.quotient C).map_id]
    exact hg₂
  obtain ⟨H₁⟩ := (KomH.quotient_map_eq_iff _ _).1 h₁
  obtain ⟨H₂⟩ := (KomH.quotient_map_eq_iff _ _).1 h₂
  exact ⟨g.hom, ⟨(Homotopy.ofEq (by simp)).trans H₁⟩, ⟨(Homotopy.ofEq (by simp)).trans H₂⟩⟩

variable {s : List Bool}

/-- If the chain map with the entries `m` between two brackets is an isomorphism modulo
homotopy, the chain map between the formal complexes of the two cubes with these entries has
an inverse up to homotopy. -/
theorem exists_homotopy_of_isIso_quotient_map_bracketHom (X Y : OrientedTangleDiagram s)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (hX : IsCommCube X.cubeFreeMap) (hY : IsCommCube Y.cubeFreeMap) (hm : IsChainMap X Y m)
    (h : IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom X Y so so' m))) :
    ∃ g, Nonempty (Homotopy
        (cubeComplexHom (hX.map_functor (Cob3l.quotient s.length))
          (hY.map_functor (Cob3l.quotient s.length)) inferInstance so X.numNegative
          inferInstance so' Y.numNegative m hm ≫ g) (𝟙 _)) ∧
      Nonempty (Homotopy
        (g ≫ cubeComplexHom (hX.map_functor (Cob3l.quotient s.length))
          (hY.map_functor (Cob3l.quotient s.length)) inferInstance so X.numNegative
          inferInstance so' Y.numNegative m hm) (𝟙 _)) := by
  rw [bracketHom_eq X Y so so' m ⟨hX, hY, hm⟩, Functor.map_comp, Functor.map_comp, eqToHom_map,
    eqToHom_map] at h
  have h' := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h
  have h'' := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance h'
  exact KomH.exists_homotopy_of_isIso_quotient_map_homMk
    (bracket_obj_of_isCommCube X (hX.map_functor (Cob3l.quotient s.length)) inferInstance so)
    (bracket_obj_of_isCommCube Y (hY.map_functor (Cob3l.quotient s.length)) inferInstance so')
    _ h''

end Inverse

end BarNatan
