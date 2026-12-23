/-
The morphism that a planar arc diagram induces from a homotopy equivalence in its hole `0` is a
homotopy equivalence.
-/
import Canon.Lemmas.BarNatan.ActEntryHomotopy
import Canon.Lemmas.BarNatan.ActEntry
import Canon.Lemmas.BarNatan.BracketMapHom
import Canon.Lemmas.BarNatan.CrossinglessBracket
import Canon.Lemmas.BarNatan.CubeEntries
import Canon.Lemmas.BarNatan.MovieLocal

/-!
# The morphism induced by a planar arc diagram from a homotopy equivalence

Bar-Natan's proof of the invariance of the bracket of a link diagram under a Reidemeister move
places the homotopy equivalence between the brackets of the two sides of the move into the rest
of the diagram: the planar algebra operations of `Kob` respect homotopies.  This file proves
that statement for the morphism `D(Ψ, I, …, I)` that a planar arc diagram `D` induces from a
morphism `Ψ` in its hole `0`, on entries.

## Main results

* `BarNatan.exists_cubeEquivData_of_homotopy`: two chain maps given by entries that are inverse
  to each other up to homotopy are the chain maps of the entries of a homotopy equivalence.
* `BarNatan.OrientedPlanarArcCode.actCubeEquivData`: the entries of a homotopy equivalence
  between the brackets of `L` and `L'` induce the entries of a homotopy equivalence between the
  brackets of the two composite diagrams.
* `BarNatan.OrientedPlanarArcCode.quotient_map_bracketMap_actEntry_comp`: the chain maps that
  `D` induces from the two chain maps of a homotopy equivalence compose to the identity modulo
  homotopy.
* `BarNatan.OrientedPlanarArcCode.isIso_quotient_map_bracketMap_actEntry`: if the chain map
  with the entries `f` between the brackets of `L` and `L'` is an isomorphism modulo homotopy,
  so is the chain map with the entries that `D` induces from `f`.
-/

open CategoryTheory

namespace BarNatan

section Read

universe v u

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {C : Type u} [Category.{v} C] [Preadditive C]
  {X : (ι → Bool) → C} {Y : (ι' → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
  {e' : ∀ t t', Y t ⟶ Y t'}

/-- **Two chain maps given by entries that are inverse to each other up to homotopy**, between
the formal complexes of two commutative cubes, are the two chain maps of the entries of a
homotopy equivalence: the entries of the two homotopies are read off the homotopies. -/
theorem exists_cubeEquivData_of_homotopy {he : IsCommCube e} {he' : IsCommCube e'}
    {lo : LinearOrder ι} {so : LinearOrder (ι → Bool)} {shift : ℤ} {lo' : LinearOrder ι'}
    {so' : LinearOrder (ι' → Bool)} {shift' : ℤ}
    (φ : cubeComplex e he lo so shift ⟶ cubeComplex e' he' lo' so' shift')
    (ψ : cubeComplex e' he' lo' so' shift' ⟶ cubeComplex e he lo so shift)
    (H : Homotopy (φ ≫ ψ) (𝟙 _)) (H' : Homotopy (ψ ≫ φ) (𝟙 _))
    (m : ∀ s t, X s ⟶ Y t) (hm : ∀ j, φ.f j = cubeMatrix m so shift j so' shift' j)
    (m' : ∀ t s, Y t ⟶ X s) (hm' : ∀ j, ψ.f j = cubeMatrix m' so' shift' j so shift j) :
    ∃ E : CubeEquivData e lo shift e' lo' shift', E.hom = m ∧ E.inv = m' := by
  obtain ⟨k, hk⟩ := exists_cubeMatrix_eq so shift so shift (fun j => j - 1)
    fun j => H.hom j (j - 1)
  obtain ⟨k', hk'⟩ := exists_cubeMatrix_eq so' shift' so' shift' (fun j => j - 1)
    fun j => H'.hom j (j - 1)
  refine ⟨⟨m, m', k, k', fun j s hs t ht => comm_of_cubeMatrix_eq φ m hm j hs ht,
    fun j t ht s hs => comm_of_cubeMatrix_eq ψ m' hm' j ht hs, fun j s hs u hu => ?_,
    fun j t ht v hv => ?_⟩, rfl, rfl⟩
  · exact entry_eq_of_homotopy H
      (fun s u => ∑ t ∈ cubeLayer ι' shift' j, m s t ≫ m' t u) (cubeDelta X) k j
      ((congrArg₂ (fun (a : cubeObj X so shift j ⟶ cubeObj Y so' shift' j)
          (b : cubeObj Y so' shift' j ⟶ cubeObj X so shift j) => a ≫ b) (hm j) (hm' j)).trans
        (cubeMatrix_comp m m' so shift j so' shift' j so shift j))
      (cubeMatrix_cubeDelta X so shift j).symm hk hs hu
  · exact entry_eq_of_homotopy H'
      (fun t v => ∑ s ∈ cubeLayer ι shift j, m' t s ≫ m s v) (cubeDelta Y) k' j
      ((congrArg₂ (fun (a : cubeObj Y so' shift' j ⟶ cubeObj X so shift j)
          (b : cubeObj X so shift j ⟶ cubeObj Y so' shift' j) => a ≫ b) (hm' j) (hm j)).trans
        (cubeMatrix_comp m' m so' shift' j so shift j so' shift' j))
      (cubeMatrix_cubeDelta Y so' shift' j).symm hk' ht hv

end Read

section Bridge

universe v u

/-- Two chain maps between two formal complexes whose underlying complexes are identified with
two complexes `A` and `B`, given by chain maps `c` from `A` to `B` and `c'` from `B` to `A`
with `c ≫ c'` homotopic to the identity, compose to the identity modulo homotopy. -/
theorem KomH.quotient_map_homMk_comp_homMk {C : Type u} [Category.{v} C] [Preadditive C]
    [Limits.HasZeroObject C] {K L : Kom C} {A B : CochainComplex C ℤ}
    (eA : K.obj = A) (eB : L.obj = B) (c : A ⟶ B) (c' : B ⟶ A)
    (h : Homotopy (c ≫ c') (𝟙 A)) :
    (KomH.quotient C).map
        (ObjectProperty.homMk (eqToHom eA ≫ c ≫ eqToHom eB.symm) : K ⟶ L) ≫
      (KomH.quotient C).map
        (ObjectProperty.homMk (eqToHom eB ≫ c' ≫ eqToHom eA.symm) : L ⟶ K) = 𝟙 _ := by
  subst eA eB
  rw [← Functor.map_comp, ← (KomH.quotient C).map_id, KomH.quotient_map_eq_iff]
  exact ⟨(Homotopy.ofEq (by simp)).trans h⟩

/-- A functor takes two morphisms between equalities of objects to morphisms that compose to the
identity as soon as it does so for the two morphisms themselves. -/
theorem map_conj_comp_map_conj_eq_id {C : Type*} [Category C] {E : Type*} [Category E]
    (F : C ⥤ E) {P A B Q : C} (e₁ : P = A) (e₂ : Q = B) (a : A ⟶ B) (b : B ⟶ A)
    (h : F.map a ≫ F.map b = 𝟙 _) :
    F.map (eqToHom e₁ ≫ a ≫ eqToHom e₂.symm) ≫ F.map (eqToHom e₂ ≫ b ≫ eqToHom e₁.symm) =
      𝟙 _ := by
  subst e₁ e₂
  simpa using h

variable {s : List Bool} (X Y : OrientedTangleDiagram s) (so : LinearOrder X.State)
  (so' : LinearOrder Y.State)
  (m : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a'))
  (m' : ∀ (a' : Y.State) (a : X.State), Cob3l.of (Y.smoothing a') ⟶ Cob3l.of (X.smoothing a))

/-- The chain maps with the entries `m` and `m'` between two brackets compose to the identity
modulo homotopy as soon as the chain maps between the formal complexes of the two cubes with
these entries do. -/
theorem quotient_map_bracketHom_comp_eq_id
    (hX : IsCommCube X.cubeFreeMap) (hY : IsCommCube Y.cubeFreeMap) (hm : IsChainMap X Y m)
    (hm' : IsChainMap Y X m')
    (h : Homotopy
      (cubeComplexHom (hX.map_functor (Cob3l.quotient s.length))
          (hY.map_functor (Cob3l.quotient s.length)) inferInstance so X.numNegative
          inferInstance so' Y.numNegative m hm ≫
        cubeComplexHom (hY.map_functor (Cob3l.quotient s.length))
          (hX.map_functor (Cob3l.quotient s.length)) inferInstance so' Y.numNegative
          inferInstance so X.numNegative m' hm') (𝟙 _)) :
    (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom X Y so so' m) ≫
      (KomH.quotient (Mat_ (Cob3l s.length))).map (bracketHom Y X so' so m') = 𝟙 _ := by
  rw [bracketHom_eq X Y so so' m ⟨hX, hY, hm⟩, bracketHom_eq Y X so' so m' ⟨hY, hX, hm'⟩]
  exact map_conj_comp_map_conj_eq_id _ _ _ _ _ (KomH.quotient_map_homMk_comp_homMk
    (bracket_obj_of_isCommCube X (hX.map_functor (Cob3l.quotient s.length)) inferInstance so)
    (bracket_obj_of_isCommCube Y (hY.map_functor (Cob3l.quotient s.length)) inferInstance so')
    _ _ h)

end Bridge

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length)
  (hD : D.IsDrawable)
  {L L' : OrientedTangleDiagram s₀}
  (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (g : ∀ (b' : L'.State) (b : L.State), Cob3l.of (L'.smoothing b') ⟶ Cob3l.of (L.smoothing b))
  (k : ∀ (b b₂ : L.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L.smoothing b₂))
  (T : ∀ j, OrientedTangleDiagram (ss j))
  (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L T j).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L' T j).arcs)

/-- **The entries induced by an arc diagram from a chain map with a one-sided inverse up to
homotopy.**  If the entries `f` followed by the entries `g` are the identity up to the homotopy
with the entries `k`, degree by degree, then the same holds for the entries that the arc
diagram induces from `f`, `g` and `k` between the composite diagrams.  Here `N` stands for the
number of negative crossings outside the hole `0`. -/
theorem sum_cubeLayer_wireActEntry_comp_wireActEntry
    (hfg : ∀ j : ℤ, ∀ s ∈ cubeLayer L.Crossing L.numNegative j,
      ∀ u ∈ cubeLayer L.Crossing L.numNegative j,
      ∑ t ∈ cubeLayer L'.Crossing L'.numNegative j, f s t ≫ g t u =
        ∑ s', cubeEdge L.cubeEdgeMap inferInstance s s' ≫ k s' u +
          ∑ u', k s u' ≫ cubeEdge L.cubeEdgeMap inferInstance u' u +
          cubeDelta (fun v => Cob3l.of (L.smoothing v)) s u)
    (N : ℕ) (j : ℤ) (a a₂ : (D.wireAct hD (pieces L T)).State)
    (ha : a ∈ cubeLayer (D.wireAct hD (pieces L T)).Crossing ((L.numNegative + N : ℕ) : ℤ) j)
    (ha₂ : a₂ ∈ cubeLayer (D.wireAct hD (pieces L T)).Crossing ((L.numNegative + N : ℕ) : ℤ) j) :
    ∑ b' ∈ cubeLayer (D.wireAct hD (pieces L' T)).Crossing ((L'.numNegative + N : ℕ) : ℤ) j,
        wireActEntry D hD f T ν ν' a b' ≫ wireActEntry D hD g T ν' ν b' a₂ =
      ∑ s', cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance a s' ≫
          wireActEntry D hD k T ν ν s' a₂ +
        ∑ u', wireActEntry D hD k T ν ν a u' ≫
          cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance u' a₂ +
        wireActEntry D hD (fun b b₂ => cubeDelta (fun v => Cob3l.of (L.smoothing v)) b b₂) T ν ν
          a a₂ := by
  classical
  have hA : (cubeHeight a : ℤ) = j + ((L.numNegative + N : ℕ) : ℤ) := (mem_cubeLayer_iff a _ j).1 ha
  have hA₂ : (cubeHeight a₂ : ℤ) = j + ((L.numNegative + N : ℕ) : ℤ) :=
    (mem_cubeLayer_iff a₂ _ j).1 ha₂
  have hhh : cubeHeight a₂ + L.numNegative = cubeHeight a + L.numNegative := by omega
  rw [D.cubeHeight_eq_sum_pieceState, sum_cubeHeight_pieces T] at hA hA₂
  push_cast at hA hA₂
  -- the entries of `f` between states of the same degree
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : ∀ (b : L.State) (b' : L'.State),
      Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'),
      ∀ b b', f₀ b b' = if b' ∈ cubeLayer L'.Crossing L'.numNegative
        ((cubeHeight b : ℤ) - L.numNegative) then f b b' else 0 := ⟨_, fun _ _ => rfl⟩
  have h1 : ∑ b' ∈ cubeLayer (D.wireAct hD (pieces L' T)).Crossing
        ((L'.numNegative + N : ℕ) : ℤ) j,
        wireActEntry D hD f T ν ν' a b' ≫ wireActEntry D hD g T ν' ν b' a₂ =
      ∑ b', wireActEntry D hD f₀ T ν ν' a b' ≫ wireActEntry D hD g T ν' ν b' a₂ := by
    unfold cubeLayer
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases ht : tailState T (D.pieceState (pieces L T) a) =
        tailState T (D.pieceState (pieces L' T) b')
    · have hB : (cubeHeight b' : ℤ) = (cubeHeight (headState T (D.pieceState (pieces L' T) b')) : ℤ) +
          ∑ l, (cubeHeight (tailState T (D.pieceState (pieces L T) a) l) : ℤ) := by
        rw [D.cubeHeight_eq_sum_pieceState, sum_cubeHeight_pieces T, ht]
        push_cast
        rfl
      have hiff : headState T (D.pieceState (pieces L' T) b') ∈
          cubeLayer L'.Crossing L'.numNegative
            ((cubeHeight (headState T (D.pieceState (pieces L T) a)) : ℤ) - L.numNegative) ↔
          (cubeHeight b' : ℤ) = j + ((L'.numNegative + N : ℕ) : ℤ) := by
        rw [mem_cubeLayer_iff, hB]
        push_cast
        constructor <;> intro h <;> linarith
      by_cases hb : (cubeHeight b' : ℤ) = j + ((L'.numNegative + N : ℕ) : ℤ)
      · rw [if_pos hb]
        refine congrArg (· ≫ _) (wireActEntry_congr D hD f T ν ν' a b' ?_)
        rw [hf₀, if_pos (hiff.2 hb)]
      · rw [if_neg hb, wireActEntry_eq_zero D hD f₀ T ν ν' a b'
          (by rw [hf₀, if_neg fun h => hb (hiff.1 h)]), Limits.zero_comp]
    · rw [wireActEntry_eq_zero_of_ne D hD f T ν ν' a b' ht,
        wireActEntry_eq_zero_of_ne D hD f₀ T ν ν' a b' ht, Limits.zero_comp, ite_self]
  rw [h1, sum_wireActEntry_comp_wireActEntry D hD f₀ g T ν ν' ν a a₂,
    add_comm (∑ s', cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance a s' ≫
      wireActEntry D hD k T ν ν s' a₂),
    sum_wireActEntry_comp_cubeEdge_add D hD k T ν ν a a₂ hhh, ← wireActEntry_add]
  by_cases ht : tailState T (D.pieceState (pieces L T) a) =
      tailState T (D.pieceState (pieces L T) a₂)
  · refine wireActEntry_congr D hD _ T ν ν a a₂ ?_
    have hs : headState T (D.pieceState (pieces L T) a) ∈ cubeLayer L.Crossing L.numNegative
        ((cubeHeight (headState T (D.pieceState (pieces L T) a)) : ℤ) - L.numNegative) := by
      rw [mem_cubeLayer_iff]
      exact le_antisymm (sub_le_iff_le_add.1 le_rfl) (le_sub_iff_add_le.1 le_rfl)
    have hu : headState T (D.pieceState (pieces L T) a₂) ∈ cubeLayer L.Crossing L.numNegative
        ((cubeHeight (headState T (D.pieceState (pieces L T) a)) : ℤ) - L.numNegative) := by
      rw [mem_cubeLayer_iff]
      rw [← ht] at hA₂
      linarith
    have h2 := hfg _ _ hs _ hu
    rw [add_comm (∑ s', cubeEdge L.cubeEdgeMap inferInstance
      (headState T (D.pieceState (pieces L T) a)) s' ≫
        k s' (headState T (D.pieceState (pieces L T) a₂)))] at h2
    refine Eq.trans ?_ h2
    rw [← Finset.univ_inter (cubeLayer L'.Crossing L'.numNegative
      ((cubeHeight (headState T (D.pieceState (pieces L T) a)) : ℤ) - L.numNegative)),
      ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hf₀]
    split_ifs
    · rfl
    · exact Limits.zero_comp
  · rw [wireActEntry_eq_zero_of_ne D hD _ T ν ν a a₂ ht,
      wireActEntry_eq_zero_of_ne D hD _ T ν ν a a₂ ht]

end Act

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀}
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- The number of negative crossings of a composite diagram: those of the diagram in the hole
`0` and those of the diagrams in the other holes. -/
theorem numNegative_composite_withActive :
    (D.composite (withActive L T) J ν hJ).numNegative =
      L.numNegative + ∑ l, (T l).numNegative :=
  (D.toPlanarArcCode.toArcDiagram.numNegative_wireActOriented D.toPlanarArcCode.isRegions.1
    D.oriented (withActive L T)).trans
    (Fin.sum_univ_succ (fun i => (withActive L T i).numNegative))

/-- **The morphism induced by a planar arc diagram from a chain map with a one-sided inverse up
to homotopy.**  If the entries `f` followed by the entries `g` are the identity of the bracket
of `L` up to the homotopy with the entries `k`, degree by degree, then the entries that `D`
induces from `f`, followed by those that it induces from `g`, are the identity of the bracket
of the composite diagram up to the homotopy with the entries that `D` induces from `k`. -/
theorem sum_cubeLayer_actEntry_comp_actEntry
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (g : ∀ (b' : L'.State) (b : L.State), Cob3l.of (L'.smoothing b') ⟶ Cob3l.of (L.smoothing b))
    (k : ∀ (b b₂ : L.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L.smoothing b₂))
    (hfg : ∀ j : ℤ, ∀ s ∈ cubeLayer L.Crossing L.numNegative j,
      ∀ u ∈ cubeLayer L.Crossing L.numNegative j,
      ∑ t ∈ cubeLayer L'.Crossing L'.numNegative j, f s t ≫ g t u =
        ∑ s', cubeEdge L.cubeEdgeMap inferInstance s s' ≫ k s' u +
          ∑ u', k s u' ≫ cubeEdge L.cubeEdgeMap inferInstance u' u +
          cubeDelta (fun v => Cob3l.of (L.smoothing v)) s u)
    (j : ℤ) (a : (D.composite (withActive L T) J ν hJ).State)
    (ha : a ∈ cubeLayer (D.composite (withActive L T) J ν hJ).Crossing
      (D.composite (withActive L T) J ν hJ).numNegative j)
    (a₂ : (D.composite (withActive L T) J ν hJ).State)
    (ha₂ : a₂ ∈ cubeLayer (D.composite (withActive L T) J ν hJ).Crossing
      (D.composite (withActive L T) J ν hJ).numNegative j) :
    ∑ b' ∈ cubeLayer (D.composite (withActive L' T) J' ν' hJ').Crossing
        (D.composite (withActive L' T) J' ν' hJ').numNegative j,
        D.actEntry f T J ν hJ J' ν' hJ' a b' ≫ D.actEntry g T J' ν' hJ' J ν hJ b' a₂ =
      ∑ s', cubeEdge (D.composite (withActive L T) J ν hJ).cubeEdgeMap inferInstance a s' ≫
          D.actEntry k T J ν hJ J ν hJ s' a₂ +
        ∑ u', D.actEntry k T J ν hJ J ν hJ a u' ≫
          cubeEdge (D.composite (withActive L T) J ν hJ).cubeEdgeMap inferInstance u' a₂ +
        cubeDelta (fun v => Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing v))
          a a₂ := by
  rw [D.numNegative_composite_withActive T J ν hJ] at ha ha₂
  have e1 : D.actEntry f T J ν hJ J' ν' hJ' =
      wireActEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1 f T ν ν' :=
    funext fun a => funext fun a' => D.actEntry_eq f T J ν hJ J' ν' hJ' a a'
  have e2 : D.actEntry g T J' ν' hJ' J ν hJ =
      wireActEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1 g T ν' ν :=
    funext fun a => funext fun a' => D.actEntry_eq g T J' ν' hJ' J ν hJ a a'
  have e3 : D.actEntry k T J ν hJ J ν hJ =
      wireActEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1 k T ν ν :=
    funext fun a => funext fun a' => D.actEntry_eq k T J ν hJ J ν hJ a a'
  rw [← D.actEntry_cubeDelta T J ν hJ a a₂, D.actEntry_eq _ T J ν hJ J ν hJ a a₂, e1, e2, e3,
    D.numNegative_composite_withActive T J' ν' hJ']
  exact sum_cubeLayer_wireActEntry_comp_wireActEntry D.toPlanarArcCode.toArcDiagram
    D.toPlanarArcCode.isRegions.1 f g k T ν ν' hfg (∑ l, (T l).numNegative) j a a₂ ha ha₂

/-- **The entries of a homotopy equivalence, placed into a planar arc diagram.**  The entries
of a homotopy equivalence between the brackets of `L` and `L'` induce, through `D`, the entries
of a homotopy equivalence between the brackets of the two composite diagrams: the two chain
maps and the two homotopies are the ones that `D` induces. -/
noncomputable def actCubeEquivData
    (E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
      L'.numNegative) :
    CubeEquivData (D.composite (withActive L T) J ν hJ).cubeEdgeMap inferInstance
      (D.composite (withActive L T) J ν hJ).numNegative
      (D.composite (withActive L' T) J' ν' hJ').cubeEdgeMap inferInstance
      (D.composite (withActive L' T) J' ν' hJ').numNegative where
  hom := D.actEntry E.hom T J ν hJ J' ν' hJ'
  inv := D.actEntry E.inv T J' ν' hJ' J ν hJ
  k := D.actEntry E.k T J ν hJ J ν hJ
  k' := D.actEntry E.k' T J' ν' hJ' J' ν' hJ'
  hom_comm := D.isChainMap_actEntry E.hom T J ν hJ J' ν' hJ' E.hom_comm
  inv_comm := D.isChainMap_actEntry E.inv T J' ν' hJ' J ν hJ E.inv_comm
  hom_inv := D.sum_cubeLayer_actEntry_comp_actEntry T J ν hJ J' ν' hJ' E.hom E.inv E.k E.hom_inv
  inv_hom := D.sum_cubeLayer_actEntry_comp_actEntry T J' ν' hJ' J ν hJ E.inv E.hom E.k' E.inv_hom

/-- **The planar algebra operations respect homotopy equivalences**, for the morphism
`D(Ψ, I, …, I)`: if the chain map with the entries `f` between the brackets of `L` and `L'` is
an isomorphism modulo homotopy, then so is the chain map with the entries that `D` induces from
`f`, between the brackets of the two composite diagrams, for all orders of their states. -/
theorem isIso_quotient_map_bracketMap_actEntry
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (hf : IsChainMap L L' f) (so₀ : LinearOrder L.State) (so₀' : LinearOrder L'.State)
    (h : IsIso ((KomH.quotient (Mat_ (Cob3l s₀.length))).map (bracketHom L L' so₀ so₀' f)))
    (so : LinearOrder (D.composite (withActive L T) J ν hJ).State)
    (so' : LinearOrder (D.composite (withActive L' T) J' ν' hJ').State) :
    IsIso ((KomH.quotient (Mat_ (Cob3l 0))).map
      (bracketMap (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
        so so' (D.actEntry f T J ν hJ J' ν' hJ')
        (D.isChainMap_actEntry f T J ν hJ J' ν' hJ' hf))) := by
  have hL := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable L.toTangleDiagram
  have hL' := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable L'.toTangleDiagram
  obtain ⟨g, ⟨H⟩, ⟨H'⟩⟩ :=
    exists_homotopy_of_isIso_quotient_map_bracketHom L L' so₀ so₀' f hL hL' hf h
  obtain ⟨g', hg'⟩ := exists_cubeMatrix_eq (X := fun a => Cob3l.of (L'.smoothing a))
    (Y := fun a => Cob3l.of (L.smoothing a)) so₀' L'.numNegative so₀ L.numNegative (fun j => j)
    fun j => g.f j
  obtain ⟨E, hE, -⟩ := exists_cubeEquivData_of_homotopy _ g H H' f
    (fun j => cubeComplexHom_f _ _ _ _ _ _ _ _ f hf j) g' hg'
  subst hE
  rw [bracketMap_eq_bracketHom]
  have hC := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
    (D.composite (withActive L T) J ν hJ).toTangleDiagram
  have hC' := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
    (D.composite (withActive L' T) J' ν' hJ').toTangleDiagram
  obtain ⟨K⟩ := (D.actCubeEquivData T J ν hJ J' ν' hJ' E).nonempty_homotopy
    (hC.map_functor (Cob3l.quotient _)) (hC'.map_functor (Cob3l.quotient _)) so so'
  obtain ⟨K'⟩ := (D.actCubeEquivData T J ν hJ J' ν' hJ' E).symm.nonempty_homotopy
    (hC'.map_functor (Cob3l.quotient _)) (hC.map_functor (Cob3l.quotient _)) so' so
  exact isIso_quotient_map_bracketHom _ _ so so' _
    (D.actCubeEquivData T J ν hJ J' ν' hJ' E).inv hC hC'
    (D.actCubeEquivData T J ν hJ J' ν' hJ' E).hom_comm
    (D.actCubeEquivData T J ν hJ J' ν' hJ' E).inv_comm K K'

/-- **The morphisms induced by a planar arc diagram from two mutually inverse homotopy
equivalences are mutually inverse modulo homotopy.**  For the entries of a homotopy equivalence
between the brackets of `L` and `L'`, the chain map with the entries that `D` induces from its
first chain map, followed by the chain map with the entries that `D` induces from its second
chain map, is the identity of the bracket of the composite diagram, modulo homotopy. -/
theorem quotient_map_bracketMap_actEntry_comp
    (E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
      L'.numNegative)
    (so : LinearOrder (D.composite (withActive L T) J ν hJ).State)
    (so' : LinearOrder (D.composite (withActive L' T) J' ν' hJ').State) :
    (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketMap (D.composite (withActive L T) J ν hJ)
          (D.composite (withActive L' T) J' ν' hJ') so so' (D.actEntry E.hom T J ν hJ J' ν' hJ')
          (D.isChainMap_actEntry E.hom T J ν hJ J' ν' hJ' E.hom_comm)) ≫
      (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketMap (D.composite (withActive L' T) J' ν' hJ')
          (D.composite (withActive L T) J ν hJ) so' so (D.actEntry E.inv T J' ν' hJ' J ν hJ)
          (D.isChainMap_actEntry E.inv T J' ν' hJ' J ν hJ E.inv_comm)) = 𝟙 _ := by
  rw [bracketMap_eq_bracketHom, bracketMap_eq_bracketHom]
  have hC := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
    (D.composite (withActive L T) J ν hJ).toTangleDiagram
  have hC' := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
    (D.composite (withActive L' T) J' ν' hJ').toTangleDiagram
  obtain ⟨K⟩ := (D.actCubeEquivData T J ν hJ J' ν' hJ' E).nonempty_homotopy
    (hC.map_functor (Cob3l.quotient _)) (hC'.map_functor (Cob3l.quotient _)) so so'
  exact quotient_map_bracketHom_comp_eq_id _ _ so so' _ _ hC hC'
    (D.actCubeEquivData T J ν hJ J' ν' hJ' E).hom_comm
    (D.actCubeEquivData T J ν hJ J' ν' hJ' E).inv_comm K

/-- The chain maps that `D` induces from two families of entries that are the two chain maps of
the entries of a homotopy equivalence compose to the identity modulo homotopy. -/
theorem quotient_map_bracketMap_actEntry_comp_of_eq
    (E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
      L'.numNegative)
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (g : ∀ (b' : L'.State) (b : L.State), Cob3l.of (L'.smoothing b') ⟶ Cob3l.of (L.smoothing b))
    (hf : IsChainMap L L' f) (hg : IsChainMap L' L g) (hE : E.hom = f) (hE' : E.inv = g)
    (so : LinearOrder (D.composite (withActive L T) J ν hJ).State)
    (so' : LinearOrder (D.composite (withActive L' T) J' ν' hJ').State) :
    (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketMap (D.composite (withActive L T) J ν hJ)
          (D.composite (withActive L' T) J' ν' hJ') so so' (D.actEntry f T J ν hJ J' ν' hJ')
          (D.isChainMap_actEntry f T J ν hJ J' ν' hJ' hf)) ≫
      (KomH.quotient (Mat_ (Cob3l 0))).map
        (bracketMap (D.composite (withActive L' T) J' ν' hJ')
          (D.composite (withActive L T) J ν hJ) so' so (D.actEntry g T J' ν' hJ' J ν hJ)
          (D.isChainMap_actEntry g T J' ν' hJ' J ν hJ hg)) = 𝟙 _ := by
  subst hE hE'
  exact D.quotient_map_bracketMap_actEntry_comp T J ν hJ J' ν' hJ' E so so'

/-- **The morphism induced from a homotopy equivalence onto a bracket without crossings has no
torsion modulo homotopy.**  If the chain map with the entries `f` between the brackets of `L`
and `L'` is an isomorphism modulo homotopy and the second composite diagram has no crossing,
then no nonzero multiple of the chain map with the entries that `D` induces from `f` is
null-homotopic; in particular it is not null-homotopic, and not homotopic to its negative. -/
theorem zsmul_quotient_map_bracketMap_actEntry_ne_zero
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (hf : IsChainMap L L' f) (so₀ : LinearOrder L.State) (so₀' : LinearOrder L'.State)
    (h : IsIso ((KomH.quotient (Mat_ (Cob3l s₀.length))).map (bracketHom L L' so₀ so₀' f)))
    (hc : (D.composite (withActive L' T) J' ν' hJ').numCrossings = 0)
    (so : LinearOrder (D.composite (withActive L T) J ν hJ).State)
    (so' : LinearOrder (D.composite (withActive L' T) J' ν' hJ').State) {n : ℤ} (hn : n ≠ 0) :
    n • (KomH.quotient (Mat_ (Cob3l 0))).map
      (bracketMap (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
        so so' (D.actEntry f T J ν hJ J' ν' hJ')
        (D.isChainMap_actEntry f T J ν hJ J' ν' hJ' hf)) ≠ 0 := by
  intro h0
  have hiso := D.isIso_quotient_map_bracketMap_actEntry T J ν hJ J' ν' hJ' f hf so₀ so₀' h so so'
  let _ := Kom.congruence_homotopic (C := Mat_ (Cob3l 0))
  have : (KomH.quotient (Mat_ (Cob3l 0))).Additive :=
    Quotient.functor_additive (Kom.homotopic _) _
  have e := congrArg (inv ((KomH.quotient (Mat_ (Cob3l 0))).map
    (bracketMap (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
      so so' (D.actEntry f T J ν hJ J' ν' hJ')
      (D.isChainMap_actEntry f T J ν hJ J' ν' hJ' hf))) ≫ ·) h0
  simp only [Preadditive.comp_zsmul, IsIso.inv_hom_id, Limits.comp_zero] at e
  exact quotient_map_zsmul_id_ne_zero hc so' hn
    (((CategoryTheory.Functor.map_zsmul _).trans
      (congrArg (n • ·) (CategoryTheory.Functor.map_id _ _))).trans
      (e.trans (CategoryTheory.Functor.map_zero _ _ _).symm))

/-- Under the hypotheses of `zsmul_quotient_map_bracketMap_actEntry_ne_zero`, the chain map
with the entries that `D` induces from `f` is not its own negative. -/
theorem bracketMap_actEntry_ne_neg
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (hf : IsChainMap L L' f) (so₀ : LinearOrder L.State) (so₀' : LinearOrder L'.State)
    (h : IsIso ((KomH.quotient (Mat_ (Cob3l s₀.length))).map (bracketHom L L' so₀ so₀' f)))
    (hc : (D.composite (withActive L' T) J' ν' hJ').numCrossings = 0)
    (so : LinearOrder (D.composite (withActive L T) J ν hJ).State)
    (so' : LinearOrder (D.composite (withActive L' T) J' ν' hJ').State) :
    bracketMap (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
        so so' (D.actEntry f T J ν hJ J' ν' hJ')
        (D.isChainMap_actEntry f T J ν hJ J' ν' hJ' hf) ≠
      -bracketMap (D.composite (withActive L T) J ν hJ)
        (D.composite (withActive L' T) J' ν' hJ') so so' (D.actEntry f T J ν hJ J' ν' hJ')
        (D.isChainMap_actEntry f T J ν hJ J' ν' hJ' hf) := by
  intro h0
  let _ := Kom.congruence_homotopic (C := Mat_ (Cob3l 0))
  have : (KomH.quotient (Mat_ (Cob3l 0))).Additive :=
    Quotient.functor_additive (Kom.homotopic _) _
  refine D.zsmul_quotient_map_bracketMap_actEntry_ne_zero T J ν hJ J' ν' hJ' f hf so₀ so₀' h hc
    so so' (n := 2) two_ne_zero ?_
  have h1 := congrArg (KomH.quotient (Mat_ (Cob3l 0))).map h0
  rw [CategoryTheory.Functor.map_neg] at h1
  rw [two_smul]
  nth_rewrite 1 [h1]
  exact neg_add_cancel _

end OrientedPlanarArcCode

end BarNatan
