import Canon.Lemmas.BarNatan.CubeHom
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Retracting the formal complex of a cube onto one object

Bar-Natan's proofs of invariance of the formal Khovanov bracket under the first and the second
Reidemeister move (*Khovanov's homology for tangles and cobordisms*, Section 4.3) exhibit the
complex of a diagram with one or two crossings as homotopy equivalent to a complex with a
single object `W`, by maps `F` from `W`, `G` to `W` and a homotopy `h` satisfying

* `dF = 0` and `Gd = 0` (`F` and `G` are chain maps),
* `GF = 1`,
* `1 - FG = dh + hd`.

This file turns such data, given entry by entry in an arbitrary preadditive category, into a
homotopy equivalence between the formal complex of a cube with no coordinates and the formal
complex of a cube:

* `BarNatan.cubeRetract`: the general statement, for a cube over any finite set of
  coordinates and an object placed at the height `r`;
* `BarNatan.CubeRetractBot`, `BarNatan.CubeRetractTop`: the data for a cube with one
  coordinate, the object being placed at the vertex `0` or at the vertex `1` (first
  Reidemeister move, for the two kinds of kinks), with the homotopy equivalences
  `CubeRetractBot.homotopyEquiv` and `CubeRetractTop.homotopyEquiv`;
* `BarNatan.CubeRetractTwo`: the data for a cube with two coordinates, the object being placed
  at height `1` (second Reidemeister move), with `CubeRetractTwo.homotopyEquiv`; such data
  come from a vertex with a circle that can be capped off and created
  (`CubeRetractTwo.ofCircle₀₁`, `CubeRetractTwo.ofCircle₁₀`), and the signs of their inclusions
  and retractions may be changed together (`CubeRetractTwo.neg`).
-/

open CategoryTheory

namespace BarNatan

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Small

/-- A statement about all vertices of the cube with no coordinates is a statement about its
single vertex. -/
theorem forall_cube_zero {P : (Fin 0 → Bool) → Prop} : (∀ s, P s) ↔ P ![] :=
  ⟨fun h => h _, fun h s => by rwa [Subsingleton.elim s ![]]⟩

/-- A statement about all vertices of the cube with one coordinate is a statement about its
two vertices. -/
theorem forall_cube_one {P : (Fin 1 → Bool) → Prop} :
    (∀ s, P s) ↔ P ![false] ∧ P ![true] := by
  refine ⟨fun h => ⟨h _, h _⟩, fun h s => ?_⟩
  have hs : s = ![s 0] := by
    ext i
    fin_cases i
    rfl
  rw [hs]
  cases s 0
  · exact h.1
  · exact h.2

/-- A statement about all vertices of the cube with two coordinates is a statement about its
four vertices. -/
theorem forall_cube_two {P : (Fin 2 → Bool) → Prop} :
    (∀ s, P s) ↔ P ![false, false] ∧ P ![false, true] ∧ P ![true, false] ∧ P ![true, true] := by
  refine ⟨fun h => ⟨h _, h _, h _, h _⟩, fun h s => ?_⟩
  have hs : s = ![s 0, s 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hs]
  cases s 0 <;> cases s 1
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- A statement about all vertices of the cube with three coordinates is a statement about
its eight vertices. -/
theorem forall_cube_three {P : (Fin 3 → Bool) → Prop} :
    (∀ s, P s) ↔ P ![false, false, false] ∧ P ![false, false, true] ∧ P ![false, true, false] ∧
      P ![false, true, true] ∧ P ![true, false, false] ∧ P ![true, false, true] ∧
      P ![true, true, false] ∧ P ![true, true, true] := by
  refine ⟨fun h => ⟨h _, h _, h _, h _, h _, h _, h _, h _⟩, fun h s => ?_⟩
  have hs : s = ![s 0, s 1, s 2] := by
    ext i
    fin_cases i <;> rfl
  rw [hs]
  cases s 0 <;> cases s 1 <;> cases s 2
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2

/-- A sum over the vertices of the cube with one coordinate. -/
theorem sum_cube_one {M : Type*} [AddCommMonoid M] (g : (Fin 1 → Bool) → M) :
    ∑ s, g s = g ![false] + g ![true] := by
  have : (Finset.univ : Finset (Fin 1 → Bool)) = {![false], ![true]} := by decide
  rw [this, Finset.sum_pair (by decide)]

/-- A sum over the vertices of the cube with two coordinates. -/
theorem sum_cube_two {M : Type*} [AddCommMonoid M] (g : (Fin 2 → Bool) → M) :
    ∑ s, g s = g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
  have : (Finset.univ : Finset (Fin 2 → Bool))
      = {![false, false], ![false, true], ![true, false], ![true, true]} := by decide
  rw [this, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  abel

end Small

section Point

variable {ι₀ : Type} [Fintype ι₀] [IsEmpty ι₀]

/-- The vertex of a cube with no coordinates has height `0`. -/
theorem cubeHeight_of_isEmpty (s : ι₀ → Bool) : cubeHeight s = 0 := by
  unfold cubeHeight
  rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]

/-- A cube with no coordinates has no edges. -/
theorem not_isCubeEdge_of_isEmpty (s s' : ι₀ → Bool) : ¬ IsCubeEdge s s' := by
  intro h
  have := h.2
  rw [cubeHeight_of_isEmpty, cubeHeight_of_isEmpty] at this
  omega

/-- The signed edge maps of a cube with no coordinates vanish. -/
theorem cubeEdge_of_isEmpty {X : (ι₀ → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (lo : LinearOrder ι₀) (s s' : ι₀ → Bool) : cubeEdge e lo s s' = 0 :=
  cubeEdge_eq_zero e lo (not_isCubeEdge_of_isEmpty s s')

/-- The single vertex of a cube with no coordinates lies in the layer of degree `j` exactly
when `j` is the opposite of the shift. -/
theorem mem_cubeLayer_of_isEmpty [DecidableEq ι₀] (s : ι₀ → Bool) (shift j : ℤ) :
    s ∈ cubeLayer ι₀ shift j ↔ j + shift = 0 := by
  rw [mem_cubeLayer_iff, cubeHeight_of_isEmpty]
  constructor <;> intro h <;> simp_all

end Point

/-- The edges out of a vertex with all coordinates `0` carry the sign `+1`. -/
theorem cubeSign_of_forall_false {ι : Type} [Fintype ι] (lo : LinearOrder ι) {s : ι → Bool}
    (hs : ∀ i, s i = false) (s' : ι → Bool) : cubeSign lo s s' = 1 := by
  unfold cubeSign
  rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ h => by
    rw [hs i] at h
    exact Bool.false_ne_true h.1), pow_zero]

section Retract

variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] [IsEmpty ι₀] {ι : Type} [Fintype ι]
  [DecidableEq ι] {X₀ : (ι₀ → Bool) → C} {e₀ : ∀ s s', X₀ s ⟶ X₀ s'} (he₀ : IsCommCube e₀)
  {X : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e)
  (lo₀ : LinearOrder ι₀) (so₀ : LinearOrder (ι₀ → Bool)) (shift₀ : ℤ)
  (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift : ℤ) (v₀ : ι₀ → Bool)

/-- The entries of a morphism from the formal complex of a cube with no coordinates: the
family `F` of morphisms out of the object at its vertex `v₀`. -/
def cubeFromPoint (F : ∀ t, X₀ v₀ ⟶ X t) (s : ι₀ → Bool) (t : ι → Bool) : X₀ s ⟶ X t :=
  eqToHom (congrArg X₀ (Subsingleton.elim s v₀)) ≫ F t

/-- The entries of a morphism to the formal complex of a cube with no coordinates: the
family `G` of morphisms into the object at its vertex `v₀`. -/
def cubeToPoint (G : ∀ t, X t ⟶ X₀ v₀) (t : ι → Bool) (s : ι₀ → Bool) : X t ⟶ X₀ s :=
  G t ≫ eqToHom (congrArg X₀ (Subsingleton.elim v₀ s))

omit [Fintype ι₀] [DecidableEq ι₀] [Fintype ι] [DecidableEq ι] [Preadditive C] in
/-- At the vertex `v₀` itself, the entries out of a cube with no coordinates are the given
morphisms. -/
theorem cubeFromPoint_self (F : ∀ t, X₀ v₀ ⟶ X t) (t : ι → Bool) :
    cubeFromPoint v₀ F v₀ t = F t := by
  simp [cubeFromPoint]

omit [Fintype ι₀] [DecidableEq ι₀] [Fintype ι] [DecidableEq ι] [Preadditive C] in
/-- At the vertex `v₀` itself, the entries into a cube with no coordinates are the given
morphisms. -/
theorem cubeToPoint_self (G : ∀ t, X t ⟶ X₀ v₀) (t : ι → Bool) :
    cubeToPoint v₀ G t v₀ = G t := by
  simp [cubeToPoint]

variable (r : ℕ) (hshift : shift₀ + r = shift) (F : ∀ t, X₀ v₀ ⟶ X t) (G : ∀ t, X t ⟶ X₀ v₀)
  (k : ∀ t t', X t ⟶ X t')

include hshift in
/-- The chain map from the formal complex of a cube with no coordinates, shifted so that its
object sits in the degree of the vertices of height `r` of a second cube, to the formal
complex of the second cube, with entries `F t` that are killed by the differential. -/
noncomputable def cubeRetractHom
    (hdF : ∀ t, cubeHeight t = r + 1 → ∑ t', F t' ≫ cubeEdge e lo t' t = 0) :
    cubeComplex e₀ he₀ lo₀ so₀ shift₀ ⟶ cubeComplex e he lo so shift :=
  cubeComplexHom he₀ he lo₀ so₀ shift₀ lo so shift (cubeFromPoint v₀ F) (by
    intro j s hs t ht
    rw [mem_cubeLayer_of_isEmpty] at hs
    rw [mem_cubeLayer_iff] at ht
    have hE : ∀ s', cubeEdge e₀ lo₀ s s' ≫ cubeFromPoint v₀ F s' t = 0 := fun s' => by
      rw [cubeEdge_of_isEmpty, Limits.zero_comp]
    rw [Finset.sum_congr rfl (fun s' _ => hE s'), Finset.sum_const_zero]
    simp only [cubeFromPoint, Category.assoc]
    rw [← Preadditive.comp_sum, hdF t (by omega), Limits.comp_zero])

include hshift in
/-- The chain map from the formal complex of a cube to the formal complex of a cube with no
coordinates, shifted so that its object sits in the degree of the vertices of height `r` of
the first cube, with entries `G t` that kill the differential. -/
noncomputable def cubeRetractInv
    (hGd : ∀ t, cubeHeight t + 1 = r → ∑ t', cubeEdge e lo t t' ≫ G t' = 0) :
    cubeComplex e he lo so shift ⟶ cubeComplex e₀ he₀ lo₀ so₀ shift₀ :=
  cubeComplexHom he he₀ lo so shift lo₀ so₀ shift₀ (cubeToPoint v₀ G) (by
    intro j t ht s hs
    rw [mem_cubeLayer_of_isEmpty] at hs
    rw [mem_cubeLayer_iff] at ht
    have hE : ∀ s', cubeToPoint v₀ G t s' ≫ cubeEdge e₀ lo₀ s' s = 0 := fun s' => by
      rw [cubeEdge_of_isEmpty, Limits.comp_zero]
    rw [Finset.sum_congr rfl (fun s' _ => hE s'), Finset.sum_const_zero]
    simp only [cubeToPoint, ← Category.assoc]
    rw [← Preadditive.sum_comp, hGd t (by omega), Limits.zero_comp])

include hshift in
/-- **Retraction of the formal complex of a cube onto one object.**  Let `X₀ v₀` be the object
of a cube with no coordinates and let a second cube be given, with morphisms `F t` from
`X₀ v₀` to its vertices and `G t` from its vertices to `X₀ v₀`, both vanishing off the height
`r`, and morphisms `k t t'` between its vertices, such that

* `dF = 0` and `Gd = 0`: the sums of the composites of the `F t'` with the signed edge maps
  into a vertex of height `r + 1`, and of the signed edge maps out of a vertex of height
  `r - 1` with the `G t'`, vanish;
* `GF = 1`: the sum of the composites `F t ≫ G t` is the identity of `X₀ v₀`;
* `1 - FG = dh + hd`: between two vertices `s`, `t` of the same height, the entry of the
  identity matrix is the sum of the composites of the signed edge maps out of `s` with `k`,
  of `k` with the signed edge maps into `t`, and of `G s ≫ F t`.

Then the formal complex of the cube with no coordinates, with its object placed in the degree
of the vertices of height `r`, is homotopy equivalent to the formal complex of the second
cube, by the chain maps with entries `F` and `G`. -/
noncomputable def cubeRetract (hF : ∀ t, cubeHeight t ≠ r → F t = 0)
    (hG : ∀ t, cubeHeight t ≠ r → G t = 0)
    (hdF : ∀ t, cubeHeight t = r + 1 → ∑ t', F t' ≫ cubeEdge e lo t' t = 0)
    (hGd : ∀ t, cubeHeight t + 1 = r → ∑ t', cubeEdge e lo t t' ≫ G t' = 0)
    (hGF : ∑ t, F t ≫ G t = 𝟙 (X₀ v₀))
    (hk : ∀ s t, cubeHeight s = cubeHeight t → cubeDelta X s t =
      ∑ s', cubeEdge e lo s s' ≫ k s' t + ∑ t', k s t' ≫ cubeEdge e lo t' t + G s ≫ F t) :
    HomotopyEquiv (cubeComplex e₀ he₀ lo₀ so₀ shift₀) (cubeComplex e he lo so shift) where
  hom := cubeRetractHom he₀ he lo₀ so₀ shift₀ lo so shift v₀ r hshift F hdF
  inv := cubeRetractInv he₀ he lo₀ so₀ shift₀ lo so shift v₀ r hshift G hGd
  homotopyHomInvId := Homotopy.ofEq (by
    ext1 j
    refine (cubeMatrix_comp (cubeFromPoint v₀ F) (cubeToPoint v₀ G) so₀ shift₀ j so shift j
      so₀ shift₀ j).trans (Eq.trans ?_ (cubeMatrix_cubeDelta X₀ so₀ shift₀ j))
    refine cubeMatrix_congr fun s hs s' _ => ?_
    obtain rfl := Subsingleton.elim s v₀
    obtain rfl := Subsingleton.elim s' s
    rw [mem_cubeLayer_of_isEmpty] at hs
    rw [cubeDelta_self]
    simp only [cubeFromPoint_self, cubeToPoint_self]
    rw [← hGF]
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
    rw [hF t, Limits.zero_comp]
    intro h
    apply ht
    rw [mem_cubeLayer_iff, h]
    omega)
  homotopyInvHomId :=
    (cubeHomotopy (cubeDelta X) (fun s t => G s ≫ F t) k
      (fun j => (cubeMatrix_cubeDelta X so shift j).symm)
      (fun j => by
        refine (cubeMatrix_comp (cubeToPoint v₀ G) (cubeFromPoint v₀ F) so shift j so₀ shift₀ j
          so shift j).trans ?_
        refine cubeMatrix_congr fun s hs t _ => ?_
        by_cases hj : j + shift₀ = 0
        · have hL : cubeLayer ι₀ shift₀ j = {v₀} := by
            ext u
            rw [mem_cubeLayer_of_isEmpty, Finset.mem_singleton]
            exact ⟨fun _ => Subsingleton.elim u v₀, fun _ => hj⟩
          rw [hL, Finset.sum_singleton, cubeFromPoint_self, cubeToPoint_self]
        · have hL : cubeLayer ι₀ shift₀ j = ∅ := by
            ext u
            rw [mem_cubeLayer_of_isEmpty]
            simp [hj]
          rw [hL, Finset.sum_empty, hG s, Limits.zero_comp]
          intro h
          rw [mem_cubeLayer_iff, h] at hs
          omega)
      (fun j s hs t ht => hk s t (by
        rw [mem_cubeLayer_iff] at hs ht
        omega))).symm

/-- The homotopy equivalence `cubeRetract` is, in every degree, the matrix of the entries `F`
out of the single vertex of the cube with no coordinates. -/
theorem cubeRetract_hom_f (hF : ∀ t, cubeHeight t ≠ r → F t = 0)
    (hG : ∀ t, cubeHeight t ≠ r → G t = 0)
    (hdF : ∀ t, cubeHeight t = r + 1 → ∑ t', F t' ≫ cubeEdge e lo t' t = 0)
    (hGd : ∀ t, cubeHeight t + 1 = r → ∑ t', cubeEdge e lo t t' ≫ G t' = 0)
    (hGF : ∑ t, F t ≫ G t = 𝟙 (X₀ v₀))
    (hk : ∀ s t, cubeHeight s = cubeHeight t → cubeDelta X s t =
      ∑ s', cubeEdge e lo s s' ≫ k s' t + ∑ t', k s t' ≫ cubeEdge e lo t' t + G s ≫ F t)
    (j : ℤ) :
    (cubeRetract he₀ he lo₀ so₀ shift₀ lo so shift v₀ r hshift F G k hF hG hdF hGd hGF hk).hom.f j
      = cubeMatrix (cubeFromPoint v₀ F) so₀ shift₀ j so shift j :=
  rfl

/-- The inverse of the homotopy equivalence `cubeRetract` is, in every degree, the matrix of
the entries `G` into the single vertex of the cube with no coordinates. -/
theorem cubeRetract_inv_f (hF : ∀ t, cubeHeight t ≠ r → F t = 0)
    (hG : ∀ t, cubeHeight t ≠ r → G t = 0)
    (hdF : ∀ t, cubeHeight t = r + 1 → ∑ t', F t' ≫ cubeEdge e lo t' t = 0)
    (hGd : ∀ t, cubeHeight t + 1 = r → ∑ t', cubeEdge e lo t t' ≫ G t' = 0)
    (hGF : ∑ t, F t ≫ G t = 𝟙 (X₀ v₀))
    (hk : ∀ s t, cubeHeight s = cubeHeight t → cubeDelta X s t =
      ∑ s', cubeEdge e lo s s' ≫ k s' t + ∑ t', k s t' ≫ cubeEdge e lo t' t + G s ≫ F t)
    (j : ℤ) :
    (cubeRetract he₀ he lo₀ so₀ shift₀ lo so shift v₀ r hshift F G k hF hG hdF hGd hGF hk).inv.f j
      = cubeMatrix (cubeToPoint v₀ G) so shift j so₀ shift₀ j :=
  rfl

end Retract

section Edges

variable {X : (Fin 1 → Bool) → C} {e : ∀ s s', X s ⟶ X s'} (lo : LinearOrder (Fin 1))
  {X' : (Fin 2 → Bool) → C} {e' : ∀ s s', X' s ⟶ X' s'} (lo' : LinearOrder (Fin 2))

/-- The edge of a cube with one coordinate carries the sign `+1`. -/
theorem cubeEdge_one : cubeEdge e lo ![false] ![true] = e ![false] ![true] := by
  rw [cubeEdge_eq e lo (by decide), cubeSign_of_forall_false lo (by decide), one_smul]

/-- The edge of a cube with two coordinates that changes the first coordinate of the lowest
vertex carries the sign `+1`. -/
theorem cubeEdge_two_bot_fst :
    cubeEdge e' lo' ![false, false] ![true, false] = e' ![false, false] ![true, false] := by
  rw [cubeEdge_eq e' lo' (by decide), cubeSign_of_forall_false lo' (by decide), one_smul]

/-- The edge of a cube with two coordinates that changes the second coordinate of the lowest
vertex carries the sign `+1`. -/
theorem cubeEdge_two_bot_snd :
    cubeEdge e' lo' ![false, false] ![false, true] = e' ![false, false] ![false, true] := by
  rw [cubeEdge_eq e' lo' (by decide), cubeSign_of_forall_false lo' (by decide), one_smul]

end Edges

section Standard

variable {X : (Fin 2 → Bool) → C} {e : ∀ s s', X s ⟶ X s'}

/-- For the standard order of the two coordinates, the edge of a cube with two coordinates
that changes the first coordinate when the second is `1` carries the sign `+1`. -/
theorem cubeEdge_two_top_fst :
    cubeEdge e (inferInstance : LinearOrder (Fin 2)) ![false, true] ![true, true]
      = e ![false, true] ![true, true] := by
  rw [cubeEdge_eq e _ (by decide), show cubeSign (inferInstance : LinearOrder (Fin 2))
    ![false, true] ![true, true] = 1 by decide, one_smul]

/-- For the standard order of the two coordinates, the edge of a cube with two coordinates
that changes the second coordinate when the first is `1` carries the sign `-1`. -/
theorem cubeEdge_two_top_snd :
    cubeEdge e (inferInstance : LinearOrder (Fin 2)) ![true, false] ![true, true]
      = -e ![true, false] ![true, true] := by
  rw [cubeEdge_eq e _ (by decide), show cubeSign (inferInstance : LinearOrder (Fin 2))
    ![true, false] ![true, true] = -1 by decide, neg_one_smul]

end Standard

section One

variable {X : (Fin 1 → Bool) → C}

/-- **The data of invariance under the first Reidemeister move, first kind.**  For a cube
with one coordinate, with edge `d : X 0 ⟶ X 1`, and an object `W`: morphisms `F : W ⟶ X 0`,
`G : X 0 ⟶ W` and `k : X 1 ⟶ X 0` such that `F ≫ d = 0`, `F ≫ G = 1`,
`d ≫ k + G ≫ F = 1` and `k ≫ d = 1`. -/
structure CubeRetractBot (e : ∀ s s', X s ⟶ X s') (W : C) where
  /-- The inclusion of `W`. -/
  F : W ⟶ X ![false]
  /-- The retraction onto `W`. -/
  G : X ![false] ⟶ W
  /-- The homotopy. -/
  k : X ![true] ⟶ X ![false]
  F_comp_edge : F ≫ e ![false] ![true] = 0
  F_comp_G : F ≫ G = 𝟙 W
  edge_comp_k : e ![false] ![true] ≫ k + G ≫ F = 𝟙 _
  k_comp_edge : k ≫ e ![false] ![true] = 𝟙 _

/-- **The data of invariance under the first Reidemeister move, second kind.**  For a cube
with one coordinate, with edge `d : X 0 ⟶ X 1`, and an object `W`: morphisms `F : W ⟶ X 1`,
`G : X 1 ⟶ W` and `k : X 1 ⟶ X 0` such that `d ≫ G = 0`, `F ≫ G = 1`, `d ≫ k = 1` and
`k ≫ d + G ≫ F = 1`. -/
structure CubeRetractTop (e : ∀ s s', X s ⟶ X s') (W : C) where
  /-- The inclusion of `W`. -/
  F : W ⟶ X ![true]
  /-- The retraction onto `W`. -/
  G : X ![true] ⟶ W
  /-- The homotopy. -/
  k : X ![true] ⟶ X ![false]
  edge_comp_G : e ![false] ![true] ≫ G = 0
  F_comp_G : F ≫ G = 𝟙 W
  edge_comp_k : e ![false] ![true] ≫ k = 𝟙 _
  k_comp_edge : k ≫ e ![false] ![true] + G ≫ F = 𝟙 _

variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] [IsEmpty ι₀] {X₀ : (ι₀ → Bool) → C}
  {e₀ : ∀ s s', X₀ s ⟶ X₀ s'} (he₀ : IsCommCube e₀) {e : ∀ s s', X s ⟶ X s'}
  (he : IsCommCube e) (lo₀ : LinearOrder ι₀) (so₀ : LinearOrder (ι₀ → Bool)) (shift₀ : ℤ)
  (lo : LinearOrder (Fin 1)) (so : LinearOrder (Fin 1 → Bool)) (v₀ : ι₀ → Bool)

/-- **The pattern of invariance under the first Reidemeister move, first kind.**  Given the
data `CubeRetractBot` for a cube with one coordinate and the object `W` at the vertex of a
cube with no coordinates, the formal complex with the single object `W`, in the degree of
`X 0`, is homotopy equivalent to the formal complex of the cube. -/
noncomputable def CubeRetractBot.homotopyEquiv (D : CubeRetractBot e (X₀ v₀)) :
    HomotopyEquiv (cubeComplex e₀ he₀ lo₀ so₀ shift₀) (cubeComplex e he lo so shift₀) := by
  refine cubeRetract he₀ he lo₀ so₀ shift₀ lo so shift₀ v₀ 0 (by simp) (cubeCol X ![false] D.F)
    (cubeRow X ![false] D.G) (cubeEntry X X ![true] ![false] D.k) ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp +decide only [forall_cube_one, sum_cube_one, cubeEntry, cubeCol, cubeRow,
    cubeDelta, cubeEdge_one, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id,
    Limits.zero_comp, Limits.comp_zero, add_zero, zero_add, and_true, true_and, false_imp_iff,
    forall_const]
  · exact D.F_comp_edge
  · exact D.F_comp_G
  · exact ⟨D.edge_comp_k.symm, D.k_comp_edge.symm⟩

/-- **The pattern of invariance under the first Reidemeister move, second kind.**  Given the
data `CubeRetractTop` for a cube with one coordinate and the object `W` at the vertex of a
cube with no coordinates, the formal complex with the single object `W`, in the degree of
`X 1`, is homotopy equivalent to the formal complex of the cube. -/
noncomputable def CubeRetractTop.homotopyEquiv (D : CubeRetractTop e (X₀ v₀)) :
    HomotopyEquiv (cubeComplex e₀ he₀ lo₀ so₀ shift₀) (cubeComplex e he lo so (shift₀ + 1)) := by
  refine cubeRetract he₀ he lo₀ so₀ shift₀ lo so (shift₀ + 1) v₀ 1 (by simp)
    (cubeCol X ![true] D.F) (cubeRow X ![true] D.G) (cubeEntry X X ![true] ![false] D.k)
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals simp +decide only [forall_cube_one, sum_cube_one, cubeEntry, cubeCol, cubeRow,
    cubeDelta, cubeEdge_one, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id,
    Limits.zero_comp, Limits.comp_zero, add_zero, zero_add, and_true, true_and, false_imp_iff,
    forall_const]
  · exact D.edge_comp_G
  · exact D.F_comp_G
  · exact ⟨D.edge_comp_k.symm, D.k_comp_edge.symm⟩

end One

section Two

variable {X : (Fin 2 → Bool) → C}

/-- **The data of invariance under the second Reidemeister move.**  For a cube with two
coordinates, with edges `a₀₁ : X 00 ⟶ X 01`, `a₁₀ : X 00 ⟶ X 10`, `d₀₁ : X 01 ⟶ X 11` and
`d₁₀ : X 10 ⟶ X 11` (so that the differential of its formal complex, for the standard order of
the coordinates, has the components `a₀₁`, `a₁₀`, `d₀₁` and `-d₁₀`), and an object `W`:
morphisms `F₀₁`, `F₁₀` from `W` to the two vertices of height `1`, morphisms `G₀₁`, `G₁₀` from
these vertices to `W`, morphisms `k₀₁`, `k₁₀` from these vertices to `X 00` and morphisms
`l₀₁`, `l₁₀` from `X 11` to these vertices, such that

* `dF = 0`: `F₀₁ ≫ d₀₁ = F₁₀ ≫ d₁₀`;
* `Gd = 0`: `a₀₁ ≫ G₀₁ + a₁₀ ≫ G₁₀ = 0`;
* `GF = 1`: `F₀₁ ≫ G₀₁ + F₁₀ ≫ G₁₀ = 1`;
* `1 - FG = dh + hd`: `a₀₁ ≫ k₀₁ + a₁₀ ≫ k₁₀ = 1` at `X 00`, `l₀₁ ≫ d₀₁ - l₁₀ ≫ d₁₀ = 1` at
  `X 11`, and at the vertices of height `1` the four identities
  `d₀₁ ≫ l₀₁ + k₀₁ ≫ a₀₁ + G₀₁ ≫ F₀₁ = 1`, `d₀₁ ≫ l₁₀ + k₀₁ ≫ a₁₀ + G₀₁ ≫ F₁₀ = 0`,
  `k₁₀ ≫ a₀₁ + G₁₀ ≫ F₀₁ - d₁₀ ≫ l₀₁ = 0`, `k₁₀ ≫ a₁₀ + G₁₀ ≫ F₁₀ - d₁₀ ≫ l₁₀ = 1`. -/
structure CubeRetractTwo (e : ∀ s s', X s ⟶ X s') (W : C) where
  /-- The inclusion of `W`, into the vertex `01`. -/
  F₀₁ : W ⟶ X ![false, true]
  /-- The inclusion of `W`, into the vertex `10`. -/
  F₁₀ : W ⟶ X ![true, false]
  /-- The retraction onto `W`, from the vertex `01`. -/
  G₀₁ : X ![false, true] ⟶ W
  /-- The retraction onto `W`, from the vertex `10`. -/
  G₁₀ : X ![true, false] ⟶ W
  /-- The homotopy, from the vertex `01` to the vertex `00`. -/
  k₀₁ : X ![false, true] ⟶ X ![false, false]
  /-- The homotopy, from the vertex `10` to the vertex `00`. -/
  k₁₀ : X ![true, false] ⟶ X ![false, false]
  /-- The homotopy, from the vertex `11` to the vertex `01`. -/
  l₀₁ : X ![true, true] ⟶ X ![false, true]
  /-- The homotopy, from the vertex `11` to the vertex `10`. -/
  l₁₀ : X ![true, true] ⟶ X ![true, false]
  F_comp_edge : F₀₁ ≫ e ![false, true] ![true, true] = F₁₀ ≫ e ![true, false] ![true, true]
  edge_comp_G :
    e ![false, false] ![false, true] ≫ G₀₁ + e ![false, false] ![true, false] ≫ G₁₀ = 0
  F_comp_G : F₀₁ ≫ G₀₁ + F₁₀ ≫ G₁₀ = 𝟙 W
  edge_comp_k :
    e ![false, false] ![false, true] ≫ k₀₁ + e ![false, false] ![true, false] ≫ k₁₀ = 𝟙 _
  id₀₁ : e ![false, true] ![true, true] ≫ l₀₁ + k₀₁ ≫ e ![false, false] ![false, true]
    + G₀₁ ≫ F₀₁ = 𝟙 _
  zero₀₁ : e ![false, true] ![true, true] ≫ l₁₀ + k₀₁ ≫ e ![false, false] ![true, false]
    + G₀₁ ≫ F₁₀ = 0
  zero₁₀ : k₁₀ ≫ e ![false, false] ![false, true] + G₁₀ ≫ F₀₁
    - e ![true, false] ![true, true] ≫ l₀₁ = 0
  id₁₀ : k₁₀ ≫ e ![false, false] ![true, false] + G₁₀ ≫ F₁₀
    - e ![true, false] ![true, true] ≫ l₁₀ = 𝟙 _
  l_comp_edge :
    l₀₁ ≫ e ![false, true] ![true, true] - l₁₀ ≫ e ![true, false] ![true, true] = 𝟙 _

variable {e : ∀ s s', X s ⟶ X s'} {W : C}

/-- The morphisms from `W` to the vertices of the cube: `F₀₁` and `F₁₀` at the vertices of
height `1`, and zero elsewhere. -/
def CubeRetractTwo.inclusion (D : CubeRetractTwo e W) (t : Fin 2 → Bool) : W ⟶ X t :=
  cubeCol X ![false, true] D.F₀₁ t + cubeCol X ![true, false] D.F₁₀ t

/-- The morphisms from the vertices of the cube to `W`: `G₀₁` and `G₁₀` at the vertices of
height `1`, and zero elsewhere. -/
def CubeRetractTwo.retraction (D : CubeRetractTwo e W) (t : Fin 2 → Bool) : X t ⟶ W :=
  cubeRow X ![false, true] D.G₀₁ t + cubeRow X ![true, false] D.G₁₀ t

/-- The entries of the homotopy: `k₀₁`, `k₁₀`, `l₀₁` and `l₁₀` between their vertices, and
zero elsewhere. -/
def CubeRetractTwo.homotopy (D : CubeRetractTwo e W) (s t : Fin 2 → Bool) : X s ⟶ X t :=
  cubeEntry X X ![false, true] ![false, false] D.k₀₁ s t
    + cubeEntry X X ![true, false] ![false, false] D.k₁₀ s t
    + cubeEntry X X ![true, true] ![false, true] D.l₀₁ s t
    + cubeEntry X X ![true, true] ![true, false] D.l₁₀ s t

/-- Two families of inclusions agree after composition with two families of morphisms out of
the vertices as soon as they do at the two vertices of height `1`. -/
theorem CubeRetractTwo.inclusion_comp_eq {X' : (Fin 2 → Bool) → C} {e' : ∀ s s', X' s ⟶ X' s'}
    (D : CubeRetractTwo e W) (D' : CubeRetractTwo e' W) {Z : (Fin 2 → Bool) → C}
    (a : ∀ t, X t ⟶ Z t) (a' : ∀ t, X' t ⟶ Z t)
    (h₀₁ : D.F₀₁ ≫ a ![false, true] = D'.F₀₁ ≫ a' ![false, true])
    (h₁₀ : D.F₁₀ ≫ a ![true, false] = D'.F₁₀ ≫ a' ![true, false]) (t : Fin 2 → Bool) :
    D.inclusion t ≫ a t = D'.inclusion t ≫ a' t := by
  revert t
  simp +decide only [CubeRetractTwo.inclusion, forall_cube_two, cubeCol, ↓reduceDIte,
    eqToHom_refl, Category.comp_id, Limits.zero_comp, add_zero, zero_add, and_true, true_and]
  exact ⟨h₀₁, h₁₀⟩

/-- Two families of retractions agree after composition with two families of morphisms into
the vertices as soon as they do at the two vertices of height `1`. -/
theorem CubeRetractTwo.comp_retraction_eq {X' : (Fin 2 → Bool) → C}
    {e' : ∀ s s', X' s ⟶ X' s'} (D : CubeRetractTwo e W) (D' : CubeRetractTwo e' W)
    {Z : (Fin 2 → Bool) → C} (a : ∀ t, Z t ⟶ X t) (a' : ∀ t, Z t ⟶ X' t)
    (h₀₁ : a ![false, true] ≫ D.G₀₁ = a' ![false, true] ≫ D'.G₀₁)
    (h₁₀ : a ![true, false] ≫ D.G₁₀ = a' ![true, false] ≫ D'.G₁₀) (t : Fin 2 → Bool) :
    a t ≫ D.retraction t = a' t ≫ D'.retraction t := by
  revert t
  simp +decide only [CubeRetractTwo.retraction, forall_cube_two, cubeRow, ↓reduceDIte,
    eqToHom_refl, Category.id_comp, Limits.comp_zero, add_zero, zero_add, and_true, true_and]
  exact ⟨h₀₁, h₁₀⟩

/-- The data of invariance under the second Reidemeister move stays such data when the signs
of the inclusions and of the retractions are changed together. -/
def CubeRetractTwo.neg (D : CubeRetractTwo e W) : CubeRetractTwo e W where
  F₀₁ := -D.F₀₁
  F₁₀ := -D.F₁₀
  G₀₁ := -D.G₀₁
  G₁₀ := -D.G₁₀
  k₀₁ := D.k₀₁
  k₁₀ := D.k₁₀
  l₀₁ := D.l₀₁
  l₁₀ := D.l₁₀
  F_comp_edge := by rw [Preadditive.neg_comp, Preadditive.neg_comp, D.F_comp_edge]
  edge_comp_G := by
    rw [Preadditive.comp_neg, Preadditive.comp_neg, ← neg_add, D.edge_comp_G, neg_zero]
  F_comp_G := by
    rw [Preadditive.neg_comp_neg, Preadditive.neg_comp_neg]
    exact D.F_comp_G
  edge_comp_k := D.edge_comp_k
  id₀₁ := by
    rw [Preadditive.neg_comp_neg]
    exact D.id₀₁
  zero₀₁ := by
    rw [Preadditive.neg_comp_neg]
    exact D.zero₀₁
  zero₁₀ := by
    rw [Preadditive.neg_comp_neg]
    exact D.zero₁₀
  id₁₀ := by
    rw [Preadditive.neg_comp_neg]
    exact D.id₁₀
  l_comp_edge := D.l_comp_edge

/-- **The data of invariance under the second Reidemeister move, from a circle at the vertex
`01`.**  In Bar-Natan's proof the vertex `01` of the square is a smoothing with a circle, and
the data come from two morphisms only: `δ : X 01 ⟶ X 00`, which caps the circle off, and
`β : X 11 ⟶ X 01`, which creates it.  They are to satisfy `a₀₁ ≫ δ = 1`, `β ≫ d₀₁ = 1`,
`β ≫ δ = 0` and `d₀₁ ≫ β + δ ≫ a₀₁ - G ≫ F = 1`, where `F = d₁₀ ≫ β` and `G = δ ≫ a₁₀`.
The object `W` is the vertex `10`, up to the isomorphism `i`. -/
def CubeRetractTwo.ofCircle₀₁ (i : W ≅ X ![true, false])
    (δ : X ![false, true] ⟶ X ![false, false]) (β : X ![true, true] ⟶ X ![false, true])
    (F : X ![true, false] ⟶ X ![false, true]) (G : X ![false, true] ⟶ X ![true, false])
    (hF : e ![true, false] ![true, true] ≫ β = F)
    (hG : δ ≫ e ![false, false] ![true, false] = G)
    (h₁ : e ![false, false] ![false, true] ≫ δ = 𝟙 _)
    (h₂ : β ≫ e ![false, true] ![true, true] = 𝟙 _) (h₃ : β ≫ δ = 0)
    (h₄ : e ![false, true] ![true, true] ≫ β + δ ≫ e ![false, false] ![false, true] - G ≫ F
      = 𝟙 _) : CubeRetractTwo e W where
  F₀₁ := i.hom ≫ F
  F₁₀ := i.hom
  G₀₁ := -(G ≫ i.inv)
  G₁₀ := i.inv
  k₀₁ := δ
  k₁₀ := 0
  l₀₁ := β
  l₁₀ := 0
  F_comp_edge := by rw [Category.assoc, ← hF, Category.assoc, h₂, Category.comp_id]
  edge_comp_G := by
    rw [Preadditive.comp_neg, ← hG, ← Category.assoc, ← Category.assoc, h₁, Category.id_comp,
      neg_add_cancel]
  F_comp_G := by
    have hFG : F ≫ G = 0 := by
      rw [← hF, ← hG, Category.assoc, ← Category.assoc β, h₃, Limits.zero_comp,
        Limits.comp_zero]
    rw [Preadditive.comp_neg, Category.assoc, ← Category.assoc F, hFG, Limits.zero_comp,
      Limits.comp_zero, neg_zero, zero_add, Iso.hom_inv_id]
  edge_comp_k := by rw [Limits.comp_zero, add_zero, h₁]
  id₀₁ := by
    rw [Preadditive.neg_comp, Category.assoc, Iso.inv_hom_id_assoc, ← sub_eq_add_neg, h₄]
  zero₀₁ := by
    rw [Limits.comp_zero, zero_add, Preadditive.neg_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, hG, add_neg_cancel]
  zero₁₀ := by rw [Limits.zero_comp, zero_add, Iso.inv_hom_id_assoc, hF, sub_self]
  id₁₀ := by rw [Limits.zero_comp, zero_add, Limits.comp_zero, sub_zero, Iso.inv_hom_id]
  l_comp_edge := by rw [Limits.zero_comp, sub_zero, h₂]

/-- **The data of invariance under the second Reidemeister move, from a circle at the vertex
`10`.**  As `BarNatan.CubeRetractTwo.ofCircle₀₁`, with the roles of the two vertices of
height `1` exchanged: `δ : X 10 ⟶ X 00` caps the circle off, `β : X 11 ⟶ X 10` creates it, and
`W` is the vertex `01`, up to the isomorphism `i`. -/
def CubeRetractTwo.ofCircle₁₀ (i : W ≅ X ![false, true])
    (δ : X ![true, false] ⟶ X ![false, false]) (β : X ![true, true] ⟶ X ![true, false])
    (F : X ![false, true] ⟶ X ![true, false]) (G : X ![true, false] ⟶ X ![false, true])
    (hF : e ![false, true] ![true, true] ≫ β = F)
    (hG : δ ≫ e ![false, false] ![false, true] = G)
    (h₁ : e ![false, false] ![true, false] ≫ δ = 𝟙 _)
    (h₂ : β ≫ e ![true, false] ![true, true] = 𝟙 _) (h₃ : β ≫ δ = 0)
    (h₄ : e ![true, false] ![true, true] ≫ β + δ ≫ e ![false, false] ![true, false] - G ≫ F
      = 𝟙 _) : CubeRetractTwo e W where
  F₀₁ := i.hom
  F₁₀ := i.hom ≫ F
  G₀₁ := i.inv
  G₁₀ := -(G ≫ i.inv)
  k₀₁ := 0
  k₁₀ := δ
  l₀₁ := 0
  l₁₀ := -β
  F_comp_edge := by rw [Category.assoc, ← hF, Category.assoc, h₂, Category.comp_id]
  edge_comp_G := by
    rw [Preadditive.comp_neg, ← hG, ← Category.assoc, ← Category.assoc, h₁, Category.id_comp,
      add_neg_cancel]
  F_comp_G := by
    have hFG : F ≫ G = 0 := by
      rw [← hF, ← hG, Category.assoc, ← Category.assoc β, h₃, Limits.zero_comp,
        Limits.comp_zero]
    rw [Preadditive.comp_neg, Category.assoc, ← Category.assoc F, hFG, Limits.zero_comp,
      Limits.comp_zero, neg_zero, add_zero, Iso.hom_inv_id]
  edge_comp_k := by rw [Limits.comp_zero, zero_add, h₁]
  id₀₁ := by rw [Limits.comp_zero, Limits.zero_comp, zero_add, zero_add, Iso.inv_hom_id]
  zero₀₁ := by
    rw [Preadditive.comp_neg, Limits.zero_comp, add_zero, Iso.inv_hom_id_assoc, hF,
      neg_add_cancel]
  zero₁₀ := by
    rw [Limits.comp_zero, sub_zero, Preadditive.neg_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, hG, add_neg_cancel]
  id₁₀ := by
    rw [Preadditive.neg_comp, Category.assoc, Iso.inv_hom_id_assoc, Preadditive.comp_neg,
      sub_neg_eq_add, ← h₄]
    abel
  l_comp_edge := by rw [Limits.zero_comp, zero_sub, Preadditive.neg_comp, neg_neg, h₂]

omit [Preadditive C] in
/-- A family of morphisms between the vertices of two cubes with two coordinates is a morphism
of cubes as soon as it commutes with the maps along the four edges. -/
theorem isCubeHom_cube_two {X' : (Fin 2 → Bool) → C} {e' : ∀ s s', X' s ⟶ X' s'}
    {α : ∀ s, X s ⟶ X' s}
    (h₁ : e ![false, false] ![false, true] ≫ α ![false, true]
      = α ![false, false] ≫ e' ![false, false] ![false, true])
    (h₂ : e ![false, false] ![true, false] ≫ α ![true, false]
      = α ![false, false] ≫ e' ![false, false] ![true, false])
    (h₃ : e ![false, true] ![true, true] ≫ α ![true, true]
      = α ![false, true] ≫ e' ![false, true] ![true, true])
    (h₄ : e ![true, false] ![true, true] ≫ α ![true, true]
      = α ![true, false] ≫ e' ![true, false] ![true, true]) : IsCubeHom e e' α := by
  unfold IsCubeHom
  simp +decide only [forall_cube_two, forall_const, false_imp_iff, true_and, and_true]
  exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩

variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] [IsEmpty ι₀] {X₀ : (ι₀ → Bool) → C}
  {e₀ : ∀ s s', X₀ s ⟶ X₀ s'} (he₀ : IsCommCube e₀) (he : IsCommCube e)
  (lo₀ : LinearOrder ι₀) (so₀ : LinearOrder (ι₀ → Bool)) (shift₀ : ℤ)
  (so : LinearOrder (Fin 2 → Bool)) (v₀ : ι₀ → Bool)

/-- **The pattern of invariance under the second Reidemeister move.**  Given the data
`CubeRetractTwo` for a cube with two coordinates and the object `W` at the vertex of a cube
with no coordinates, the formal complex with the single object `W`, in the degree of the
vertices of height `1`, is homotopy equivalent to the formal complex of the cube, for the
standard order of its two coordinates. -/
noncomputable def CubeRetractTwo.homotopyEquiv (D : CubeRetractTwo e (X₀ v₀)) :
    HomotopyEquiv (cubeComplex e₀ he₀ lo₀ so₀ shift₀)
      (cubeComplex e he (inferInstance : LinearOrder (Fin 2)) so (shift₀ + 1)) := by
  refine cubeRetract he₀ he lo₀ so₀ shift₀ inferInstance so (shift₀ + 1) v₀ 1 (by simp)
    D.inclusion D.retraction D.homotopy ?_ ?_ ?_ ?_ ?_ ?_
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

/-- The homotopy equivalence of the second Reidemeister move is, in every degree, the matrix
of the inclusions of `W` into the vertices of the cube. -/
theorem CubeRetractTwo.homotopyEquiv_hom_f (D : CubeRetractTwo e (X₀ v₀)) (j : ℤ) :
    (D.homotopyEquiv he₀ he lo₀ so₀ shift₀ so v₀).hom.f j
      = cubeMatrix (cubeFromPoint v₀ D.inclusion) so₀ shift₀ j so (shift₀ + 1) j :=
  rfl

/-- The inverse of the homotopy equivalence of the second Reidemeister move is, in every
degree, the matrix of the retractions of the vertices of the cube onto `W`. -/
theorem CubeRetractTwo.homotopyEquiv_inv_f (D : CubeRetractTwo e (X₀ v₀)) (j : ℤ) :
    (D.homotopyEquiv he₀ he lo₀ so₀ shift₀ so v₀).inv.f j
      = cubeMatrix (cubeToPoint v₀ D.retraction) so (shift₀ + 1) j so₀ shift₀ j :=
  rfl

end Two

end BarNatan
