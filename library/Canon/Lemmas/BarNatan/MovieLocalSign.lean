/-
The homotopy equivalences of degree zero between the brackets of the two sides of the first and
of the second Reidemeister move are unique up to sign and up to homotopy.
-/
import Canon.Lemmas.BarNatan.MovieLocal
import Canon.Lemmas.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.SlotAdditive

/-!
# The chain maps of the Reidemeister moves are unique up to sign

A homotopy equivalence of degree `0` between the brackets of the two sides of the first or of
the second Reidemeister move is unique up to sign and up to homotopy (Bar-Natan, *Khovanov's
homology for tangles and cobordisms*, Section 8.3).  The bracket of the side with crossings
retracts onto the bracket of the side without crossings, which is one smoothing without loops.
A homotopy equivalence of degree `0`, composed with the inclusion or with the retraction, is
an endomorphism of degree `0` of that smoothing, hence an integer multiple of the identity; the
integer is `1` or `-1` because the multiple is invertible, as one sees after closing up the
smoothing by a planar arc diagram and applying Khovanov's topological field theory.

## Main results

* `BarNatan.cubeComplexHom_comp_eq_zsmul_id`: a chain map from the formal complex of a cube
  with no coordinates to that of a cube and back is a multiple of the identity when the sum of
  the composites of the entries is.
* `BarNatan.Cob3l.eq_one_or_neg_one_of_zsmul_eq_id`: only the multiples `1` and `-1` of a
  morphism can be the identity of a smoothing that can be closed up.
* `BarNatan.LocalRetract.map_eq_or_eq_neg_toPoint`,
  `BarNatan.LocalRetract.map_eq_or_eq_neg_fromPoint`: two homotopy equivalences of degree `0`
  onto, or from, the bracket of a diagram without crossings that the bracket of another diagram
  retracts onto agree up to sign and up to homotopy.
* `BarNatan.map_bracketHom_eq_or_eq_neg_of_kink`, `BarNatan.map_bracketHom_eq_or_eq_neg_of_bigon`
  and their primed versions: the first and the second Reidemeister move, in the two
  directions.

The statements are about entries, not about the structure `BarNatan.LocalEquiv` of
`Canon/BarNatan/MovieEntry.lean`, which this file does not import: a homotopy equivalence of
degree `0` is given by entries that commute with the differentials, are of degree `0` and
whose chain map is an isomorphism modulo homotopy.
-/

open CategoryTheory

namespace BarNatan

section Multiple

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasZeroObject C]

omit [Limits.HasZeroObject C] in
/-- The class modulo homotopy of an integer multiple of a chain map is the multiple of its
class. -/
theorem KomH.quotient_map_zsmul {K L : Kom C} (n : ℤ) (f : K ⟶ L) :
    (KomH.quotient C).map (n • f) = n • (KomH.quotient C).map f := by
  let _ := Kom.congruence_homotopic (C := C)
  have : (KomH.quotient C).Additive := Quotient.functor_additive (Kom.homotopic C) _
  exact Functor.map_zsmul _

omit [Limits.HasZeroObject C] in
/-- Two chain maps between formal complexes whose underlying complexes are identified with two
complexes `A` and `B`, given by chain maps `c` and `c'` from `A` to `B` such that `c` is
homotopic to `n • c'`, have classes modulo homotopy that differ by the factor `n`. -/
theorem KomH.quotient_map_eq_zsmul_of_homotopy {K' K L L' : Kom C} {A B : CochainComplex C ℤ}
    (e₁ : K' = K) (eA : K.obj = A) (eB : L.obj = B) (e₂ : L = L') (c c' : A ⟶ B) (n : ℤ)
    (H : Homotopy c (n • c')) :
    (KomH.quotient C).map (eqToHom e₁ ≫
        (ObjectProperty.homMk (eqToHom eA ≫ c ≫ eqToHom eB.symm) : K ⟶ L) ≫ eqToHom e₂) =
      n • (KomH.quotient C).map (eqToHom e₁ ≫
        (ObjectProperty.homMk (eqToHom eA ≫ c' ≫ eqToHom eB.symm) : K ⟶ L) ≫ eqToHom e₂) := by
  subst e₁ e₂ eA eB
  rw [← KomH.quotient_map_zsmul, KomH.quotient_map_eq_iff]
  exact ⟨(Homotopy.ofEq (by simp)).trans (H.trans (Homotopy.ofEq (by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl)))⟩

end Multiple

section PointComp

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] [IsEmpty ι₀]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {X₀ : (ι₀ → Bool) → C} {e₀ : ∀ s s', X₀ s ⟶ X₀ s'} (he₀ : IsCommCube e₀)
  {X : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e)
  (lo₀ : LinearOrder ι₀) (so₀ : LinearOrder (ι₀ → Bool)) (shift₀ : ℤ)
  (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift : ℤ)

/-- **A chain map from the formal complex of a cube with no coordinates to that of a cube and
back is a multiple of the identity** as soon as the sum of the composites of the entries
through the vertices of the layer of the cube in the degree of the point is that multiple of
the identity of the object of the point. -/
theorem cubeComplexHom_comp_eq_zsmul_id (m₁ : ∀ s t, X₀ s ⟶ X t)
    (hm₁ : ∀ j : ℤ, ∀ s ∈ cubeLayer ι₀ shift₀ j, ∀ t ∈ cubeLayer ι shift (j + 1),
      ∑ t', m₁ s t' ≫ cubeEdge e lo t' t = ∑ s', cubeEdge e₀ lo₀ s s' ≫ m₁ s' t)
    (m₂ : ∀ t s, X t ⟶ X₀ s)
    (hm₂ : ∀ j : ℤ, ∀ t ∈ cubeLayer ι shift j, ∀ s ∈ cubeLayer ι₀ shift₀ (j + 1),
      ∑ s', m₂ t s' ≫ cubeEdge e₀ lo₀ s' s = ∑ t', cubeEdge e lo t t' ≫ m₂ t' s)
    (n : ℤ) (v₀ : ι₀ → Bool)
    (h : ∑ t ∈ cubeLayer ι shift (-shift₀), m₁ v₀ t ≫ m₂ t v₀ = n • 𝟙 (X₀ v₀)) :
    cubeComplexHom he₀ he lo₀ so₀ shift₀ lo so shift m₁ hm₁ ≫
        cubeComplexHom he he₀ lo so shift lo₀ so₀ shift₀ m₂ hm₂ =
      n • 𝟙 (cubeComplex e₀ he₀ lo₀ so₀ shift₀) := by
  refine HomologicalComplex.hom_ext _ _ fun j => ?_
  have h1 : n • 𝟙 (cubeObj X₀ so₀ shift₀ j) =
      cubeMatrix (fun s t => n • cubeDelta X₀ s t) so₀ shift₀ j so₀ shift₀ j := by
    rw [← cubeMatrix_cubeDelta, cubeMatrix_zsmul]
  refine (cubeMatrix_comp m₁ m₂ so₀ shift₀ j so shift j so₀ shift₀ j).trans
    (Eq.trans ?_ h1.symm)
  refine cubeMatrix_congr fun a ha u _ => ?_
  obtain rfl : a = v₀ := Subsingleton.elim _ _
  obtain rfl : u = a := Subsingleton.elim _ _
  rw [mem_cubeLayer_of_isEmpty] at ha
  obtain rfl : j = -shift₀ := by omega
  rw [cubeDelta_self]
  exact h

end PointComp

section BracketMultiple

variable {s : List Bool}

/-- The classes modulo homotopy of the chain maps with the entries `m` and `m'` between two
brackets differ by the factor `n` as soon as the chain map between the formal complexes of the
two cubes with the entries `m` is homotopic to `n` times the one with the entries `m'`. -/
theorem quotient_map_bracketHom_eq_zsmul (X Y : OrientedTangleDiagram s)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (m m' : ∀ (a : X.State) (a' : Y.State),
      Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
    (hX : IsCommCube X.cubeFreeMap) (hY : IsCommCube Y.cubeFreeMap) (hm : IsChainMap X Y m)
    (hm' : IsChainMap X Y m') (n : ℤ)
    (H : Homotopy
      (cubeComplexHom (hX.map_functor (Cob3l.quotient s.length))
        (hY.map_functor (Cob3l.quotient s.length)) inferInstance so X.numNegative
        inferInstance so' Y.numNegative m hm)
      (n • cubeComplexHom (hX.map_functor (Cob3l.quotient s.length))
        (hY.map_functor (Cob3l.quotient s.length)) inferInstance so X.numNegative
        inferInstance so' Y.numNegative m' hm')) :
    (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom X Y so so' m) =
      n • (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom X Y so so' m') := by
  rw [bracketHom_eq X Y so so' m ⟨hX, hY, hm⟩, bracketHom_eq X Y so so' m' ⟨hX, hY, hm'⟩]
  exact KomH.quotient_map_eq_zsmul_of_homotopy _
    (bracket_obj_of_isCommCube X (hX.map_functor (Cob3l.quotient s.length)) inferInstance so)
    (bracket_obj_of_isCommCube Y (hY.map_functor (Cob3l.quotient s.length)) inferInstance so')
    _ _ _ n H

end BracketMultiple

section Unit

/-- A disk with two marked points can be closed up by a planar arc diagram: one hole carrying
the two marked points, joined by an arc, and no marked point on the outer circle. -/
theorem exists_isDrawable_arcDiagram_two : ∃ D : ArcDiagram (Fin 1) (fun _ => 2) 0, D.IsDrawable :=
  ⟨{ pair := Sum.elim (fun q => q.elim0) (fun y => Sum.inr ⟨y.1, ![1, 0] y.2⟩)
     loops := 0 }, by decide⟩

/-- A disk with four marked points can be closed up by a planar arc diagram: one hole carrying
the four marked points, joined in pairs by two arcs, and no marked point on the outer
circle. -/
theorem exists_isDrawable_arcDiagram_four : ∃ D : ArcDiagram (Fin 1) (fun _ => 4) 0, D.IsDrawable :=
  ⟨{ pair := Sum.elim (fun q => q.elim0) (fun y => Sum.inr ⟨y.1, ![1, 0, 3, 2] y.2⟩)
     loops := 0 }, by decide⟩

/-- **Only the multiples `1` and `-1` of a morphism can be the identity of a smoothing**, as
soon as the disk of the smoothing can be closed up by a planar arc diagram: closing up and
applying Khovanov's topological field theory turns the identity of the smoothing into the
identity of a free module of positive rank, which is not divisible by `n` unless `n` is `1` or
`-1`. -/
theorem Cob3l.eq_one_or_neg_one_of_zsmul_eq_id {k : ℕ}
    (hk : ∃ D : ArcDiagram (Fin 1) (fun _ => k) 0, D.IsDrawable) {O : Smoothing k} {n : ℤ}
    {b : Cob3l.of O ⟶ Cob3l.of O} (h : n • b = 𝟙 (Cob3l.of O)) : n = 1 ∨ n = -1 := by
  obtain ⟨D, hD⟩ := hk
  have h1 : (D.coblOp hD).map (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of O)
      (fun _ => n • b) = n • (D.coblOp hD).map (X := fun _ => Cob3l.of O)
        (Y := fun _ => Cob3l.of O) (fun _ => b) := by
    have h2 := (D.isSlotAdditive_coblOp hD).map_zsmul (X := fun _ => Cob3l.of O)
      (Y := fun _ => Cob3l.of O) (fun _ => n) (fun _ => b)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h2
    exact h2
  have h3 : (D.coblOp hD).map (X := fun _ => Cob3l.of O) (Y := fun _ => Cob3l.of O)
      (fun _ => n • b) = 𝟙 _ := by
    rw [h]
    exact (D.coblOp hD).map_id _
  have h4 := congrArg khovanovFunctor.map (h1.symm.trans h3)
  rw [Functor.map_zsmul, khovanovFunctor.map_id] at h4
  have h5 := congrArg (fun f => f.hom (Pi.single ∅ 1) ∅) h4
  simp only [ModuleCat.hom_zsmul, ModuleCat.hom_id, LinearMap.id_coe] at h5
  exact Int.eq_one_or_neg_one_of_mul_eq_one h5

open TangleDiagram in
/-- The smoothings of the strand and of the two parallel strands have no loops. -/
theorem card_loop_strand_parallel :
    Fintype.card (strand.smoothing ![]).Loop = 0 ∧
      Fintype.card (parallel.smoothing ![]).Loop = 0 := by
  decide +kernel

end Unit

section EquivMultiple

universe v u

variable {ι : Type*} {V : Type u} [Category.{v} V] [Preadditive V] {c : ComplexShape ι}
  {A B : HomologicalComplex V c} (E : HomotopyEquiv A B)

/-- A chain map `φ` such that the homotopy equivalence `E` followed by `φ` is `n` times the
identity is homotopic to `n` times the inverse of `E`. -/
theorem nonempty_homotopy_zsmul_inv_of_hom_comp (n : ℤ) (φ : B ⟶ A)
    (h : E.hom ≫ φ = n • 𝟙 A) : Nonempty (Homotopy φ (n • E.inv)) :=
  ⟨(Homotopy.ofEq (Category.id_comp φ).symm).trans
    ((E.homotopyInvHomId.symm.compRight φ).trans (Homotopy.ofEq (by
      rw [Category.assoc, h, Preadditive.comp_zsmul, Category.comp_id])))⟩

/-- A chain map `φ` such that `φ` followed by the inverse of the homotopy equivalence `E` is
`n` times the identity is homotopic to `n` times `E`. -/
theorem nonempty_homotopy_zsmul_hom_of_comp_inv (n : ℤ) (φ : A ⟶ B)
    (h : φ ≫ E.inv = n • 𝟙 A) : Nonempty (Homotopy φ (n • E.hom)) :=
  ⟨(Homotopy.ofEq (Category.comp_id φ).symm).trans
    ((E.homotopyInvHomId.symm.compLeft φ).trans (Homotopy.ofEq (by
      rw [← Category.assoc, h, Preadditive.zsmul_comp, Category.id_comp])))⟩

/-- If `φ` has a right inverse `g` up to homotopy, then the homotopy equivalence `E` followed
by `φ` has the right inverse `g` followed by the inverse of `E`, up to homotopy. -/
theorem nonempty_homotopy_hom_comp_comp_inv (φ : B ⟶ A) (g : A ⟶ B)
    (Hg : Homotopy (φ ≫ g) (𝟙 B)) : Nonempty (Homotopy ((E.hom ≫ φ) ≫ g ≫ E.inv) (𝟙 A)) :=
  ⟨(Homotopy.ofEq (by simp only [Category.assoc])).trans
    (((Hg.compRight E.inv).compLeft E.hom).trans
      ((Homotopy.ofEq (by rw [Category.id_comp])).trans E.homotopyHomInvId))⟩

/-- If `φ` has a right inverse `g` up to homotopy, then `φ` followed by the inverse of the
homotopy equivalence `E` has the right inverse `E` followed by `g`, up to homotopy. -/
theorem nonempty_homotopy_comp_inv_comp_hom (φ : A ⟶ B) (g : B ⟶ A)
    (Hg : Homotopy (φ ≫ g) (𝟙 A)) : Nonempty (Homotopy ((φ ≫ E.inv) ≫ E.hom ≫ g) (𝟙 A)) :=
  ⟨(Homotopy.ofEq (by simp only [Category.assoc])).trans
    (((E.homotopyInvHomId.compRight g).compLeft φ).trans
      ((Homotopy.ofEq (by rw [Category.id_comp])).trans Hg))⟩

end EquivMultiple

section Sign

variable {s : List Bool}

namespace LocalRetract

variable {L P : OrientedTangleDiagram s} [IsEmpty P.Crossing] (D : LocalRetract L P)

/-- **A homotopy equivalence of degree `0` onto the bracket of a diagram without crossings is
the retraction, up to sign and up to homotopy.**  Let the bracket of `L` retract onto the
bracket of `P`, whose smoothing has no loops and whose identity is not a multiple of a
morphism by an integer other than `1` and `-1`.  The inclusion followed by a homotopy
equivalence of degree `0` with the entries `m` is an endomorphism of degree `0` of the
smoothing of `P`, hence `n` times the identity; so the equivalence is homotopic to `n` times
the retraction, and `n` is `1` or `-1` because the equivalence is invertible up to homotopy. -/
theorem exists_quotient_map_bracketHom_eq_zsmul_toEntry [IsEmpty (P.smoothing D.v₀).Loop]
    (hunit : ∀ (n : ℤ) (b : Cob3l.of (P.smoothing D.v₀) ⟶ Cob3l.of (P.smoothing D.v₀)),
      n • b = 𝟙 (Cob3l.of (P.smoothing D.v₀)) → n = 1 ∨ n = -1)
    {m : ∀ (t : L.State) (u : P.State), Cob3l.of (L.smoothing t) ⟶ Cob3l.of (P.smoothing u)}
    (so : LinearOrder L.State) (so' : LinearOrder P.State) (hm : IsChainMap L P m)
    (hd : ∀ t u, m t u ∈ Cob3l.homogeneous (L.smoothing t) (P.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade P u))
    (hi : IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L P so so' m))) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L P so so' m) =
        n • (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L P so so' D.toEntry) := by
  have hS : ∑ t ∈ cubeLayer L.Crossing (L.numNegative : ℤ) (-(P.numNegative : ℤ)),
      D.data.F t ≫ m t D.v₀ ∈
        Cob3l.homogeneous (P.smoothing D.v₀) (P.smoothing D.v₀) 0 := by
    refine sum_mem fun t _ => ?_
    have h := Cob3l.comp_mem_homogeneous (D.F_degree t) (hd t D.v₀)
    rwa [sub_add_sub_cancel, sub_self] at h
  obtain ⟨n, hn⟩ := Cob3l.exists_eq_zsmul_id_of_mem_homogeneous hS
  have hsum : ∑ t ∈ cubeLayer L.Crossing (L.numNegative : ℤ) (-(P.numNegative : ℤ)),
      D.fromEntry D.v₀ t ≫ m t D.v₀ = n • 𝟙 (Cob3l.of (P.smoothing D.v₀)) :=
    (Finset.sum_congr rfl fun t _ => by rw [D.fromEntry_self]).trans hn
  have hcomp := cubeComplexHom_comp_eq_zsmul_id
    ((isCommCube_point (P := P)).map_functor (Cob3l.quotient s.length))
    (D.comm.map_functor (Cob3l.quotient s.length)) inferInstance so' P.numNegative inferInstance
    so L.numNegative D.fromEntry D.isChainMap_fromEntry m hm n D.v₀ hsum
  have hcomp' := hcomp
  rw [D.homotopyEquiv_hom so so'] at hcomp'
  obtain ⟨H⟩ := nonempty_homotopy_zsmul_inv_of_hom_comp (D.homotopyEquiv so so') n _ hcomp'
  rw [← D.homotopyEquiv_inv so so'] at H
  refine ⟨n, ?_, quotient_map_bracketHom_eq_zsmul L P so so' m D.toEntry D.comm
    isCommCube_point hm D.isChainMap_toEntry n H⟩
  obtain ⟨g, ⟨Hg⟩, -⟩ := exists_homotopy_of_isIso_quotient_map_bracketHom L P so so' m
    D.comm isCommCube_point hm hi
  obtain ⟨H'⟩ := nonempty_homotopy_hom_comp_comp_inv (D.homotopyEquiv so so') _ g Hg
  rw [← D.homotopyEquiv_hom so so'] at H'
  obtain ⟨b, hb⟩ : ∃ b : Cob3l.of (P.smoothing D.v₀) ⟶ Cob3l.of (P.smoothing D.v₀),
      (∑ t ∈ cubeLayer L.Crossing (L.numNegative : ℤ) (-(P.numNegative : ℤ)),
        D.fromEntry D.v₀ t ≫ m t D.v₀) ≫ b = 𝟙 (Cob3l.of (P.smoothing D.v₀)) :=
    exists_comp_eq_id_of_homotopy _ _ _ _ _ _ _ _ _ _ H'
      (fun u u' => ∑ t ∈ cubeLayer L.Crossing (L.numNegative : ℤ) (-(P.numNegative : ℤ)),
        D.fromEntry u t ≫ m t u')
      (cubeMatrix_comp D.fromEntry m so' _ _ so _ _ so' _ _) D.v₀ D.v₀
  rw [hsum, Preadditive.zsmul_comp, Category.id_comp] at hb
  exact hunit n b hb

/-- **A homotopy equivalence of degree `0` from the bracket of a diagram without crossings is
the inclusion, up to sign and up to homotopy.**  Let the bracket of `L` retract onto the
bracket of `P`, whose smoothing has no loops and whose identity is not a multiple of a
morphism by an integer other than `1` and `-1`.  A homotopy equivalence of degree `0` with the
entries `m`, followed by the retraction, is an endomorphism of degree `0` of the smoothing of
`P`, hence `n` times the identity; so the equivalence is homotopic to `n` times the inclusion,
and `n` is `1` or `-1` because the equivalence is invertible up to homotopy. -/
theorem exists_quotient_map_bracketHom_eq_zsmul_fromEntry [IsEmpty (P.smoothing D.v₀).Loop]
    (hunit : ∀ (n : ℤ) (b : Cob3l.of (P.smoothing D.v₀) ⟶ Cob3l.of (P.smoothing D.v₀)),
      n • b = 𝟙 (Cob3l.of (P.smoothing D.v₀)) → n = 1 ∨ n = -1)
    {m : ∀ (u : P.State) (t : L.State), Cob3l.of (P.smoothing u) ⟶ Cob3l.of (L.smoothing t)}
    (so : LinearOrder L.State) (so' : LinearOrder P.State) (hm : IsChainMap P L m)
    (hd : ∀ u t, m u t ∈ Cob3l.homogeneous (P.smoothing u) (L.smoothing t)
      (LocalEquiv.grade P u - LocalEquiv.grade L t))
    (hi : IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom P L so' so m))) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom P L so' so m) =
        n • (KomH.quotient (Mat_ (Cob3l s.length))).map
          (bracketHom P L so' so D.fromEntry) := by
  have hS : ∑ t ∈ cubeLayer L.Crossing (L.numNegative : ℤ) (-(P.numNegative : ℤ)),
      m D.v₀ t ≫ D.data.G t ∈
        Cob3l.homogeneous (P.smoothing D.v₀) (P.smoothing D.v₀) 0 := by
    refine sum_mem fun t _ => ?_
    have h := Cob3l.comp_mem_homogeneous (hd D.v₀ t) (D.G_degree t)
    rwa [sub_add_sub_cancel, sub_self] at h
  obtain ⟨n, hn⟩ := Cob3l.exists_eq_zsmul_id_of_mem_homogeneous hS
  have hsum : ∑ t ∈ cubeLayer L.Crossing (L.numNegative : ℤ) (-(P.numNegative : ℤ)),
      m D.v₀ t ≫ D.toEntry t D.v₀ = n • 𝟙 (Cob3l.of (P.smoothing D.v₀)) :=
    (Finset.sum_congr rfl fun t _ => by rw [D.toEntry_self]).trans hn
  have hcomp := cubeComplexHom_comp_eq_zsmul_id
    ((isCommCube_point (P := P)).map_functor (Cob3l.quotient s.length))
    (D.comm.map_functor (Cob3l.quotient s.length)) inferInstance so' P.numNegative inferInstance
    so L.numNegative m hm D.toEntry D.isChainMap_toEntry n D.v₀ hsum
  have hcomp' := hcomp
  rw [D.homotopyEquiv_inv so so'] at hcomp'
  obtain ⟨H⟩ := nonempty_homotopy_zsmul_hom_of_comp_inv (D.homotopyEquiv so so') n _ hcomp'
  rw [← D.homotopyEquiv_hom so so'] at H
  refine ⟨n, ?_, quotient_map_bracketHom_eq_zsmul P L so' so m D.fromEntry
    isCommCube_point D.comm hm D.isChainMap_fromEntry n H⟩
  obtain ⟨g, ⟨Hg⟩, -⟩ := exists_homotopy_of_isIso_quotient_map_bracketHom P L so' so m
    isCommCube_point D.comm hm hi
  obtain ⟨H'⟩ := nonempty_homotopy_comp_inv_comp_hom (D.homotopyEquiv so so') _ g Hg
  rw [← D.homotopyEquiv_inv so so'] at H'
  obtain ⟨b, hb⟩ : ∃ b : Cob3l.of (P.smoothing D.v₀) ⟶ Cob3l.of (P.smoothing D.v₀),
      (∑ t ∈ cubeLayer L.Crossing (L.numNegative : ℤ) (-(P.numNegative : ℤ)),
        m D.v₀ t ≫ D.toEntry t D.v₀) ≫ b = 𝟙 (Cob3l.of (P.smoothing D.v₀)) :=
    exists_comp_eq_id_of_homotopy _ _ _ _ _ _ _ _ _ _ H'
      (fun u u' => ∑ t ∈ cubeLayer L.Crossing (L.numNegative : ℤ) (-(P.numNegative : ℤ)),
        m u t ≫ D.toEntry t u')
      (cubeMatrix_comp m D.toEntry so' _ _ so _ _ so' _ _) D.v₀ D.v₀
  rw [hsum, Preadditive.zsmul_comp, Category.id_comp] at hb
  exact hunit n b hb

/-- **Two homotopy equivalences of degree `0` onto the bracket of a diagram without crossings
agree up to sign and up to homotopy**, when the bracket of `L` retracts onto the bracket of
`P`, whose smoothing has no loops and whose identity is not a multiple of a morphism by an
integer other than `1` and `-1`. -/
theorem map_eq_or_eq_neg_toPoint [IsEmpty (P.smoothing D.v₀).Loop]
    (hunit : ∀ (n : ℤ) (b : Cob3l.of (P.smoothing D.v₀) ⟶ Cob3l.of (P.smoothing D.v₀)),
      n • b = 𝟙 (Cob3l.of (P.smoothing D.v₀)) → n = 1 ∨ n = -1)
    {m₁ m₂ : ∀ (t : L.State) (u : P.State),
      Cob3l.of (L.smoothing t) ⟶ Cob3l.of (P.smoothing u)}
    (so : LinearOrder L.State) (so' : LinearOrder P.State)
    (c₁ : IsChainMap L P m₁)
    (d₁ : ∀ t u, m₁ t u ∈ Cob3l.homogeneous (L.smoothing t) (P.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade P u))
    (i₁ : IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L P so so' m₁)))
    (c₂ : IsChainMap L P m₂)
    (d₂ : ∀ t u, m₂ t u ∈ Cob3l.homogeneous (L.smoothing t) (P.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade P u))
    (i₂ : IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L P so so' m₂))) :
    (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L P so so' m₁) =
        (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L P so so' m₂) ∨
      (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L P so so' m₁) =
        -(KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom L P so so' m₂) := by
  obtain ⟨n, hn, h₁⟩ := D.exists_quotient_map_bracketHom_eq_zsmul_toEntry hunit so so' c₁ d₁ i₁
  obtain ⟨m, hm, h₂⟩ := D.exists_quotient_map_bracketHom_eq_zsmul_toEntry hunit so so' c₂ d₂ i₂
  rw [h₁, h₂]
  rcases hn with rfl | rfl <;> rcases hm with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by rw [one_smul, neg_smul, one_smul, neg_neg])
  · exact Or.inr (by rw [one_smul, neg_smul, one_smul])
  · exact Or.inl rfl

/-- **Two homotopy equivalences of degree `0` from the bracket of a diagram without crossings
agree up to sign and up to homotopy**, when the bracket of `L` retracts onto the bracket of
`P`, whose smoothing has no loops and whose identity is not a multiple of a morphism by an
integer other than `1` and `-1`. -/
theorem map_eq_or_eq_neg_fromPoint [IsEmpty (P.smoothing D.v₀).Loop]
    (hunit : ∀ (n : ℤ) (b : Cob3l.of (P.smoothing D.v₀) ⟶ Cob3l.of (P.smoothing D.v₀)),
      n • b = 𝟙 (Cob3l.of (P.smoothing D.v₀)) → n = 1 ∨ n = -1)
    {m₁ m₂ : ∀ (u : P.State) (t : L.State),
      Cob3l.of (P.smoothing u) ⟶ Cob3l.of (L.smoothing t)}
    (so : LinearOrder L.State) (so' : LinearOrder P.State)
    (c₁ : IsChainMap P L m₁)
    (d₁ : ∀ u t, m₁ u t ∈ Cob3l.homogeneous (P.smoothing u) (L.smoothing t)
      (LocalEquiv.grade P u - LocalEquiv.grade L t))
    (i₁ : IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom P L so' so m₁)))
    (c₂ : IsChainMap P L m₂)
    (d₂ : ∀ u t, m₂ u t ∈ Cob3l.homogeneous (P.smoothing u) (L.smoothing t)
      (LocalEquiv.grade P u - LocalEquiv.grade L t))
    (i₂ : IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom P L so' so m₂))) :
    (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom P L so' so m₁) =
        (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom P L so' so m₂) ∨
      (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom P L so' so m₁) =
        -(KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom P L so' so m₂) := by
  obtain ⟨n, hn, h₁⟩ :=
    D.exists_quotient_map_bracketHom_eq_zsmul_fromEntry hunit so so' c₁ d₁ i₁
  obtain ⟨m, hm, h₂⟩ :=
    D.exists_quotient_map_bracketHom_eq_zsmul_fromEntry hunit so so' c₂ d₂ i₂
  rw [h₁, h₂]
  rcases hn with rfl | rfl <;> rcases hm with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (by rw [one_smul, neg_smul, one_smul, neg_neg])
  · exact Or.inr (by rw [one_smul, neg_smul, one_smul])
  · exact Or.inl rfl

end LocalRetract

end Sign

section MainSign

open TangleDiagram

/-- The smoothing of an oriented strand has no loops. -/
theorem isEmpty_loop_of_strand {a c : Bool} (P : OrientedTangleDiagram [a, c])
    (hP : P.toTangleDiagram = strand) (v : P.State) : IsEmpty (P.smoothing v).Loop := by
  obtain ⟨T', st', h1', h2', h3'⟩ := P
  subst hP
  have : IsEmpty strand.Crossing := inferInstanceAs (IsEmpty (Fin 0))
  obtain rfl : v = ![] := Subsingleton.elim _ _
  exact Fintype.card_eq_zero_iff.1 card_loop_strand_parallel.1

/-- The smoothing of two oriented strands apart has no loops. -/
theorem isEmpty_loop_of_parallel {a b c d : Bool} (P : OrientedTangleDiagram [a, b, c, d])
    (hP : P.toTangleDiagram = parallel) (v : P.State) : IsEmpty (P.smoothing v).Loop := by
  obtain ⟨T', st', h1', h2', h3'⟩ := P
  subst hP
  have : IsEmpty parallel.Crossing := inferInstanceAs (IsEmpty (Fin 0))
  obtain rfl : v = ![] := Subsingleton.elim _ _
  exact Fintype.card_eq_zero_iff.1 card_loop_strand_parallel.2

/-- **The first Reidemeister move, up to sign.**  Two chain maps of degree `0` from the bracket
of an oriented strand with a curl to the bracket of the strand that are homotopy equivalences,
given by their entries, agree up to sign and up to homotopy. -/
theorem map_bracketHom_eq_or_eq_neg_of_kink {a c : Bool} (b : Bool)
    {L L' : OrientedTangleDiagram [a, c]} (hL : L.toTangleDiagram = kink b)
    (hL' : L'.toTangleDiagram = strand)
    {m₁ m₂ : ∀ (t : L.State) (u : L'.State),
      Cob3l.of (L.smoothing t) ⟶ Cob3l.of (L'.smoothing u)}
    (so : LinearOrder L.State) (so' : LinearOrder L'.State)
    (c₁ : IsChainMap L L' m₁)
    (d₁ : ∀ t u, m₁ t u ∈ Cob3l.homogeneous (L.smoothing t) (L'.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade L' u))
    (i₁ : IsIso ((KomH.quotient (Mat_ (Cob3l [a, c].length))).map
      (bracketHom L L' so so' m₁)))
    (c₂ : IsChainMap L L' m₂)
    (d₂ : ∀ t u, m₂ t u ∈ Cob3l.homogeneous (L.smoothing t) (L'.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade L' u))
    (i₂ : IsIso ((KomH.quotient (Mat_ (Cob3l [a, c].length))).map
      (bracketHom L L' so so' m₂))) :
    (KomH.quotient (Mat_ (Cob3l [a, c].length))).map (bracketHom L L' so so' m₁) =
        (KomH.quotient (Mat_ (Cob3l [a, c].length))).map
          (bracketHom L L' so so' m₂) ∨
      (KomH.quotient (Mat_ (Cob3l [a, c].length))).map (bracketHom L L' so so' m₁) =
        -(KomH.quotient (Mat_ (Cob3l [a, c].length))).map
          (bracketHom L L' so so' m₂) := by
  have : IsEmpty L'.Crossing :=
    TangleDiagram.isEmpty_crossing _ (congrArg TangleDiagram.numCrossings hL')
  obtain ⟨D⟩ := nonempty_localRetract_kink b L L' hL hL'
  have := isEmpty_loop_of_strand L' hL' D.v₀
  exact D.map_eq_or_eq_neg_toPoint (fun n b h =>
    Cob3l.eq_one_or_neg_one_of_zsmul_eq_id exists_isDrawable_arcDiagram_two h) so so' c₁ d₁ i₁ c₂ d₂
    i₂

/-- **The first Reidemeister move backwards, up to sign.**  Two chain maps of degree `0` from
the bracket of an oriented strand to the bracket of the strand with a curl that are homotopy
equivalences, given by their entries, agree up to sign and up to homotopy. -/
theorem map_bracketHom_eq_or_eq_neg_of_kink' {a c : Bool} (b : Bool)
    {L L' : OrientedTangleDiagram [a, c]} (hL : L.toTangleDiagram = kink b)
    (hL' : L'.toTangleDiagram = strand)
    {m₁ m₂ : ∀ (t : L'.State) (u : L.State),
      Cob3l.of (L'.smoothing t) ⟶ Cob3l.of (L.smoothing u)}
    (so : LinearOrder L.State) (so' : LinearOrder L'.State)
    (c₁ : IsChainMap L' L m₁)
    (d₁ : ∀ t u, m₁ t u ∈ Cob3l.homogeneous (L'.smoothing t) (L.smoothing u)
      (LocalEquiv.grade L' t - LocalEquiv.grade L u))
    (i₁ : IsIso ((KomH.quotient (Mat_ (Cob3l [a, c].length))).map
      (bracketHom L' L so' so m₁)))
    (c₂ : IsChainMap L' L m₂)
    (d₂ : ∀ t u, m₂ t u ∈ Cob3l.homogeneous (L'.smoothing t) (L.smoothing u)
      (LocalEquiv.grade L' t - LocalEquiv.grade L u))
    (i₂ : IsIso ((KomH.quotient (Mat_ (Cob3l [a, c].length))).map
      (bracketHom L' L so' so m₂))) :
    (KomH.quotient (Mat_ (Cob3l [a, c].length))).map (bracketHom L' L so' so m₁) =
        (KomH.quotient (Mat_ (Cob3l [a, c].length))).map
          (bracketHom L' L so' so m₂) ∨
      (KomH.quotient (Mat_ (Cob3l [a, c].length))).map (bracketHom L' L so' so m₁) =
        -(KomH.quotient (Mat_ (Cob3l [a, c].length))).map
          (bracketHom L' L so' so m₂) := by
  have : IsEmpty L'.Crossing :=
    TangleDiagram.isEmpty_crossing _ (congrArg TangleDiagram.numCrossings hL')
  obtain ⟨D⟩ := nonempty_localRetract_kink b L L' hL hL'
  have := isEmpty_loop_of_strand L' hL' D.v₀
  exact D.map_eq_or_eq_neg_fromPoint (fun n b h =>
    Cob3l.eq_one_or_neg_one_of_zsmul_eq_id exists_isDrawable_arcDiagram_two h) so so' c₁ d₁ i₁ c₂ d₂
    i₂

/-- **The second Reidemeister move, up to sign.**  Two chain maps of degree `0` from the
bracket of two oriented strands of which one passes over the other and back to the bracket of
the two strands apart that are homotopy equivalences, given by their entries, agree up to sign
and up to homotopy. -/
theorem map_bracketHom_eq_or_eq_neg_of_bigon {a b c d : Bool}
    {L L' : OrientedTangleDiagram [a, b, c, d]} (hL : L.toTangleDiagram = bigon)
    (hL' : L'.toTangleDiagram = parallel)
    {m₁ m₂ : ∀ (t : L.State) (u : L'.State),
      Cob3l.of (L.smoothing t) ⟶ Cob3l.of (L'.smoothing u)}
    (so : LinearOrder L.State) (so' : LinearOrder L'.State)
    (c₁ : IsChainMap L L' m₁)
    (d₁ : ∀ t u, m₁ t u ∈ Cob3l.homogeneous (L.smoothing t) (L'.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade L' u))
    (i₁ : IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d].length))).map
      (bracketHom L L' so so' m₁)))
    (c₂ : IsChainMap L L' m₂)
    (d₂ : ∀ t u, m₂ t u ∈ Cob3l.homogeneous (L.smoothing t) (L'.smoothing u)
      (LocalEquiv.grade L t - LocalEquiv.grade L' u))
    (i₂ : IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d].length))).map
      (bracketHom L L' so so' m₂))) :
    (KomH.quotient (Mat_ (Cob3l [a, b, c, d].length))).map (bracketHom L L' so so' m₁) =
        (KomH.quotient (Mat_ (Cob3l [a, b, c, d].length))).map
          (bracketHom L L' so so' m₂) ∨
      (KomH.quotient (Mat_ (Cob3l [a, b, c, d].length))).map (bracketHom L L' so so' m₁) =
        -(KomH.quotient (Mat_ (Cob3l [a, b, c, d].length))).map
          (bracketHom L L' so so' m₂) := by
  have : IsEmpty L'.Crossing :=
    TangleDiagram.isEmpty_crossing _ (congrArg TangleDiagram.numCrossings hL')
  obtain ⟨D⟩ := nonempty_localRetract_bigon L L' hL hL'
  have := isEmpty_loop_of_parallel L' hL' D.v₀
  exact D.map_eq_or_eq_neg_toPoint (fun n b h =>
    Cob3l.eq_one_or_neg_one_of_zsmul_eq_id exists_isDrawable_arcDiagram_four h) so so' c₁ d₁ i₁ c₂ d₂
    i₂

/-- **The second Reidemeister move backwards, up to sign.**  Two chain maps of degree `0` from
the bracket of two oriented strands apart to the bracket of the two strands of which one passes
over the other and back that are homotopy equivalences, given by their entries, agree up to
sign and up to homotopy. -/
theorem map_bracketHom_eq_or_eq_neg_of_bigon' {a b c d : Bool}
    {L L' : OrientedTangleDiagram [a, b, c, d]} (hL : L.toTangleDiagram = bigon)
    (hL' : L'.toTangleDiagram = parallel)
    {m₁ m₂ : ∀ (t : L'.State) (u : L.State),
      Cob3l.of (L'.smoothing t) ⟶ Cob3l.of (L.smoothing u)}
    (so : LinearOrder L.State) (so' : LinearOrder L'.State)
    (c₁ : IsChainMap L' L m₁)
    (d₁ : ∀ t u, m₁ t u ∈ Cob3l.homogeneous (L'.smoothing t) (L.smoothing u)
      (LocalEquiv.grade L' t - LocalEquiv.grade L u))
    (i₁ : IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d].length))).map
      (bracketHom L' L so' so m₁)))
    (c₂ : IsChainMap L' L m₂)
    (d₂ : ∀ t u, m₂ t u ∈ Cob3l.homogeneous (L'.smoothing t) (L.smoothing u)
      (LocalEquiv.grade L' t - LocalEquiv.grade L u))
    (i₂ : IsIso ((KomH.quotient (Mat_ (Cob3l [a, b, c, d].length))).map
      (bracketHom L' L so' so m₂))) :
    (KomH.quotient (Mat_ (Cob3l [a, b, c, d].length))).map (bracketHom L' L so' so m₁) =
        (KomH.quotient (Mat_ (Cob3l [a, b, c, d].length))).map
          (bracketHom L' L so' so m₂) ∨
      (KomH.quotient (Mat_ (Cob3l [a, b, c, d].length))).map (bracketHom L' L so' so m₁) =
        -(KomH.quotient (Mat_ (Cob3l [a, b, c, d].length))).map
          (bracketHom L' L so' so m₂) := by
  have : IsEmpty L'.Crossing :=
    TangleDiagram.isEmpty_crossing _ (congrArg TangleDiagram.numCrossings hL')
  obtain ⟨D⟩ := nonempty_localRetract_bigon L L' hL hL'
  have := isEmpty_loop_of_parallel L' hL' D.v₀
  exact D.map_eq_or_eq_neg_fromPoint (fun n b h =>
    Cob3l.eq_one_or_neg_one_of_zsmul_eq_id exists_isDrawable_arcDiagram_four h) so so' c₁ d₁ i₁ c₂ d₂
    i₂

end MainSign

end BarNatan
