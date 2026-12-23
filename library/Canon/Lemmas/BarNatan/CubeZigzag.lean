import Canon.Lemmas.BarNatan.CubeCone
import Canon.Lemmas.BarNatan.CubeRetract
import Canon.Lemmas.BarNatan.Cone

/-!
# The pattern of invariance under the third Reidemeister move, for cubes

The formal complex of a commutative cube with `n + 1` coordinates is the cone, shifted by `-1`,
of the chain map between the formal complexes of its two faces on which the last coordinate is
constant (`BarNatan.cubeComplexConeIso`).  Combined with the invariance of cones under
homotopy equivalences (`CochainComplex.mappingCone.nonempty_homotopyEquiv_of_zigzag`), this
gives a criterion for the formal complexes of two cubes to be homotopy equivalent, which is
the soft algebra in Bar-Natan's proof of invariance of the formal Khovanov bracket under the
third Reidemeister move (*Khovanov's homology for tangles and cobordisms*, Section 4.3): the
two cubes are those of the two sides of the move, the last coordinate is the crossing of the
two strands that the third one passes, one pair of faces is simplified by the second
Reidemeister move and the other pair is the same on both sides.

The conclusions hold for all orders of the coordinates and all listings of the layers, by
`BarNatan.nonempty_cubeComplex_iso`.

The criterion comes in three forms, each in two variants for the two halves of Lemma 4.5 there:
for arbitrary homotopy equivalences (`nonempty_homotopyEquiv_cubeComplex_of_zigzag`), for
chain maps given by their entries (`nonempty_homotopyEquiv_cubeComplex_of_entries`), and for
cubes with three coordinates whose faces carry the data of invariance under the second
Reidemeister move (`nonempty_homotopyEquiv_cubeComplex_of_retractTwo`).
-/

open CategoryTheory CochainComplex

namespace BarNatan

universe v u

variable {n : ℕ} {C : Type u} [Category.{v} C] [Preadditive C]

/-- Every linear order on `Fin n` extends to a linear order on `Fin (n + 1)` in which the last
element comes before all the others. -/
theorem exists_linearOrder_last_lt (lo : LinearOrder (Fin n)) :
    ∃ lo' : LinearOrder (Fin (n + 1)),
      (∀ i j : Fin n, lo'.lt i.castSucc j.castSucc ↔ lo.lt i j) ∧
        ∀ i : Fin n, lo'.lt (Fin.last n) i.castSucc := by
  let f : Fin (n + 1) → WithBot (Fin n) := Fin.lastCases ⊥ (fun i => (i : WithBot (Fin n)))
  have hf : Function.Injective f := by
    intro a b h
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j => simp [f] at h
    | cast i =>
      induction b using Fin.lastCases with
      | last => simp [f] at h
      | cast j => simpa [f] using h
  have h1 : ∀ i : Fin n, f i.castSucc = (i : WithBot (Fin n)) := fun i => by simp [f]
  have h2 : f (Fin.last n) = ⊥ := by simp [f]
  refine ⟨@LinearOrder.lift' _ _ (@WithBot.linearOrder _ lo) f hf, fun i j => ?_, fun i => ?_⟩
  · change @LT.lt (WithBot (Fin n)) (@WithBot.instLT _ lo.toLT) (f i.castSucc) (f j.castSucc) ↔ _
    rw [h1, h1]
    exact @WithBot.coe_lt_coe (Fin n) i j lo.toLT
  · change @LT.lt (WithBot (Fin n)) (@WithBot.instLT _ lo.toLT) (f (Fin.last n)) (f i.castSucc)
    rw [h1, h2]
    exact @WithBot.bot_lt_coe (Fin n) lo.toLT i

/-- The formal complex of a commutative cube with `n + 1` coordinates, for any order of the
coordinates and any listing of the layers, is homotopy equivalent to the mapping cone, shifted
by `-1`, of the chain map between the formal complexes of its two faces on which the last
coordinate is constant. -/
theorem nonempty_homotopyEquiv_cubeComplex_cone {X : (Fin (n + 1) → Bool) → C}
    {e : ∀ s s', X s ⟶ X s'} (he : IsCommCube e) (lo' : LinearOrder (Fin (n + 1)))
    (so' : LinearOrder (Fin (n + 1) → Bool)) (lo : LinearOrder (Fin n))
    (so : LinearOrder (Fin n → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex e he lo' so' shift)
      ((mappingCone (cubeFaceMap he lo so shift))⟦(-1 : ℤ)⟧)) := by
  obtain ⟨lo₀, hlo, hlast⟩ := exists_linearOrder_last_lt lo
  obtain ⟨i⟩ := nonempty_cubeComplex_iso e he lo' lo₀ so' so' shift
  exact ⟨HomotopyEquiv.ofIso (i ≪≫ cubeComplexConeIso he lo₀ lo hlo hlast so' so shift)⟩

/-- **The pattern of invariance under the third Reidemeister move**, for cubes.  Let `e_L` and
`e_R` be two commutative cubes with `n + 1` coordinates.  Suppose that the formal complexes of
their faces where the last coordinate is `0` both receive a homotopy equivalence from one
complex `Ω`, that the formal complexes of their faces where the last coordinate is `1` are
related by a homotopy equivalence `b`, and that the two resulting maps from `Ω` to the complex
of the second face of `e_R` are homotopic.  Then the formal complexes of `e_L` and `e_R` are
homotopy equivalent. -/
theorem nonempty_homotopyEquiv_cubeComplex_of_zigzag {X_L X_R : (Fin (n + 1) → Bool) → C}
    {e_L : ∀ s s', X_L s ⟶ X_L s'} {e_R : ∀ s s', X_R s ⟶ X_R s'} (hL : IsCommCube e_L)
    (hR : IsCommCube e_R) (lo : LinearOrder (Fin n)) (so : LinearOrder (Fin n → Bool))
    (shift : ℤ) {Ω : CochainComplex (Mat_ C) ℤ}
    (f_L : Ω ⟶ cubeComplex _ (hL.face false) lo so shift)
    (f_R : Ω ⟶ cubeComplex _ (hR.face false) lo so shift)
    (b : cubeComplex _ (hL.face true) lo so shift ⟶ cubeComplex _ (hR.face true) lo so shift)
    (hf_L : HomologicalComplex.homotopyEquivalences _ _ f_L)
    (hf_R : HomologicalComplex.homotopyEquivalences _ _ f_R)
    (hb : HomologicalComplex.homotopyEquivalences _ _ b)
    (H : Homotopy (f_L ≫ cubeFaceMap hL lo so shift ≫ b) (f_R ≫ cubeFaceMap hR lo so shift))
    (lo_L lo_R : LinearOrder (Fin (n + 1))) (so_L so_R : LinearOrder (Fin (n + 1) → Bool)) :
    Nonempty (HomotopyEquiv (cubeComplex e_L hL lo_L so_L shift)
      (cubeComplex e_R hR lo_R so_R shift)) := by
  have : Limits.HasZeroObject (Mat_ C) := Limits.hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨E_L⟩ := nonempty_homotopyEquiv_cubeComplex_cone hL lo_L so_L lo so shift
  obtain ⟨E_R⟩ := nonempty_homotopyEquiv_cubeComplex_cone hR lo_R so_R lo so shift
  obtain ⟨E⟩ := nonempty_homotopyEquiv_shift
    (mappingCone.nonempty_homotopyEquiv_of_zigzag _ _ f_L f_R b hf_L hf_R hb H) (-1)
  exact ⟨E_L.trans (E.trans E_R.symm)⟩

/-- **The pattern of invariance under the second variant of the third Reidemeister move**, for
cubes.  Let `e_L` and `e_R` be two commutative cubes with `n + 1` coordinates.  Suppose that
the formal complexes of their faces where the last coordinate is `1` both map by a homotopy
equivalence to one complex `Ω`, that the formal complexes of their faces where the last
coordinate is `0` are related by a homotopy equivalence `a`, and that the two resulting maps
from the complex of the first face of `e_L` to `Ω` are homotopic.  Then the formal complexes
of `e_L` and `e_R` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_cubeComplex_of_zigzag' {X_L X_R : (Fin (n + 1) → Bool) → C}
    {e_L : ∀ s s', X_L s ⟶ X_L s'} {e_R : ∀ s s', X_R s ⟶ X_R s'} (hL : IsCommCube e_L)
    (hR : IsCommCube e_R) (lo : LinearOrder (Fin n)) (so : LinearOrder (Fin n → Bool))
    (shift : ℤ) {Ω : CochainComplex (Mat_ C) ℤ}
    (g_L : cubeComplex _ (hL.face true) lo so shift ⟶ Ω)
    (g_R : cubeComplex _ (hR.face true) lo so shift ⟶ Ω)
    (a : cubeComplex _ (hL.face false) lo so shift ⟶ cubeComplex _ (hR.face false) lo so shift)
    (hg_L : HomologicalComplex.homotopyEquivalences _ _ g_L)
    (hg_R : HomologicalComplex.homotopyEquivalences _ _ g_R)
    (ha : HomologicalComplex.homotopyEquivalences _ _ a)
    (H : Homotopy (cubeFaceMap hL lo so shift ≫ g_L) (a ≫ cubeFaceMap hR lo so shift ≫ g_R))
    (lo_L lo_R : LinearOrder (Fin (n + 1))) (so_L so_R : LinearOrder (Fin (n + 1) → Bool)) :
    Nonempty (HomotopyEquiv (cubeComplex e_L hL lo_L so_L shift)
      (cubeComplex e_R hR lo_R so_R shift)) := by
  have : Limits.HasZeroObject (Mat_ C) := Limits.hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨E_L⟩ := nonempty_homotopyEquiv_cubeComplex_cone hL lo_L so_L lo so shift
  obtain ⟨E_R⟩ := nonempty_homotopyEquiv_cubeComplex_cone hR lo_R so_R lo so shift
  obtain ⟨E⟩ := nonempty_homotopyEquiv_shift
    (mappingCone.nonempty_homotopyEquiv_of_zigzag' _ _ g_L g_R a hg_L hg_R ha H) (-1)
  exact ⟨E_L.trans (E.trans E_R.symm)⟩

section Entries

variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {X₀ : (ι₀ → Bool) → C}
  {e₀ : ∀ s s', X₀ s ⟶ X₀ s'} (he₀ : IsCommCube e₀) (lo₀ : LinearOrder ι₀)
  (so₀ : LinearOrder (ι₀ → Bool)) (shift₀ : ℤ) {X_L X_R : (Fin (n + 1) → Bool) → C}
  {e_L : ∀ s s', X_L s ⟶ X_L s'} {e_R : ∀ s s', X_R s ⟶ X_R s'} (hL : IsCommCube e_L)
  (hR : IsCommCube e_R) (lo : LinearOrder (Fin n)) (so : LinearOrder (Fin n → Bool)) (shift : ℤ)

/-- **The pattern of invariance under the third Reidemeister move**, for cubes, with the
comparison made entry by entry.  Let `e_L` and `e_R` be two commutative cubes with `n + 1`
coordinates.  Suppose that the formal complexes of their faces where the last coordinate is
`0` both receive a homotopy equivalence from the formal complex of a third cube, with entries
`m_L` and `m_R`, that their faces where the last coordinate is `1` are related by an
isomorphism of cubes `β`, and that the entries `m_L`, followed by the edges of `e_L` that
change the last coordinate and by `β`, are the entries `m_R` followed by the edges of `e_R`
that change the last coordinate.  Then the formal complexes of `e_L` and `e_R` are homotopy
equivalent. -/
theorem nonempty_homotopyEquiv_cubeComplex_of_entries
    (f_L : cubeComplex e₀ he₀ lo₀ so₀ shift₀ ⟶ cubeComplex _ (hL.face false) lo so shift)
    (f_R : cubeComplex e₀ he₀ lo₀ so₀ shift₀ ⟶ cubeComplex _ (hR.face false) lo so shift)
    (hf_L : HomologicalComplex.homotopyEquivalences _ _ f_L)
    (hf_R : HomologicalComplex.homotopyEquivalences _ _ f_R)
    (m_L : ∀ s t, X₀ s ⟶ X_L (cubeSnoc t false)) (m_R : ∀ s t, X₀ s ⟶ X_R (cubeSnoc t false))
    (hm_L : ∀ j, f_L.f j = cubeMatrix m_L so₀ shift₀ j so shift j)
    (hm_R : ∀ j, f_R.f j = cubeMatrix m_R so₀ shift₀ j so shift j)
    (β : ∀ t, X_L (cubeSnoc t true) ≅ X_R (cubeSnoc t true))
    (hβ : IsCubeHom (X := fun t => X_L (cubeSnoc t true)) (X' := fun t => X_R (cubeSnoc t true))
      (fun t t' => e_L (cubeSnoc t true) (cubeSnoc t' true))
      (fun t t' => e_R (cubeSnoc t true) (cubeSnoc t' true)) (fun t => (β t).hom))
    (hΨ : ∀ s t, m_L s t ≫ e_L (cubeSnoc t false) (cubeSnoc t true) ≫ (β t).hom
      = m_R s t ≫ e_R (cubeSnoc t false) (cubeSnoc t true))
    (lo_L lo_R : LinearOrder (Fin (n + 1))) (so_L so_R : LinearOrder (Fin (n + 1) → Bool)) :
    Nonempty (HomotopyEquiv (cubeComplex e_L hL lo_L so_L shift)
      (cubeComplex e_R hR lo_R so_R shift)) := by
  refine nonempty_homotopyEquiv_cubeComplex_of_zigzag hL hR lo so shift f_L f_R
    (cubeComplexMap (hL.face true) (hR.face true) hβ lo so shift) hf_L hf_R
    ⟨HomotopyEquiv.ofIso (cubeComplexMapIso (hL.face true) (hR.face true) β hβ lo so shift), rfl⟩
    (Homotopy.ofEq ?_) lo_L lo_R so_L so_R
  ext1 j
  refine (congrArg (· ≫ cubeObjMap (X := fun t => X_L (cubeSnoc t false))
      (fun t => e_L (cubeSnoc t false) (cubeSnoc t true)) so shift j ≫
      cubeObjMap (X := fun t => X_L (cubeSnoc t true)) (fun t => (β t).hom) so shift j)
    (hm_L j)).trans (Eq.trans ?_ (congrArg (· ≫ cubeObjMap
      (X := fun t => X_R (cubeSnoc t false)) (fun t => e_R (cubeSnoc t false) (cubeSnoc t true))
      so shift j) (hm_R j)).symm)
  refine (congrArg (cubeMatrix m_L so₀ shift₀ j so shift j ≫ ·)
    (cubeObjMap_comp_cubeMatrix (X := fun t => X_L (cubeSnoc t false))
      (fun t => e_L (cubeSnoc t false) (cubeSnoc t true))
      (fun s t => (β s).hom ≫ cubeDelta (fun t => X_R (cubeSnoc t true)) s t) so shift j so
      shift j)).trans ?_
  refine (cubeMatrix_comp m_L _ so₀ shift₀ j so shift j so shift j).trans (Eq.trans ?_
    (cubeMatrix_comp_cubeObjMap m_R (fun t => e_R (cubeSnoc t false) (cubeSnoc t true)) so₀
      shift₀ j so shift j).symm)
  refine cubeMatrix_congr fun s _ t ht => ?_
  have h := sum_comp_cubeDelta (fun t => X_R (cubeSnoc t true)) ht
    (fun t' => m_L s t' ≫ e_L (cubeSnoc t' false) (cubeSnoc t' true) ≫ (β t').hom)
  simp only [Category.assoc] at h ⊢
  rw [h]
  exact hΨ s t

/-- **The pattern of invariance under the second variant of the third Reidemeister move**, for
cubes, with the comparison made entry by entry.  Let `e_L` and `e_R` be two commutative cubes
with `n + 1` coordinates.  Suppose that the formal complexes of their faces where the last
coordinate is `1` both map by a homotopy equivalence to the formal complex of a third cube,
with entries `m_L` and `m_R`, that their faces where the last coordinate is `0` are related by
an isomorphism of cubes `α`, and that the edges of `e_L` that change the last coordinate,
followed by the entries `m_L`, are `α` followed by the edges of `e_R` that change the last
coordinate and by the entries `m_R`.  Then the formal complexes of `e_L` and `e_R` are
homotopy equivalent. -/
theorem nonempty_homotopyEquiv_cubeComplex_of_entries'
    (g_L : cubeComplex _ (hL.face true) lo so shift ⟶ cubeComplex e₀ he₀ lo₀ so₀ shift₀)
    (g_R : cubeComplex _ (hR.face true) lo so shift ⟶ cubeComplex e₀ he₀ lo₀ so₀ shift₀)
    (hg_L : HomologicalComplex.homotopyEquivalences _ _ g_L)
    (hg_R : HomologicalComplex.homotopyEquivalences _ _ g_R)
    (m_L : ∀ t s, X_L (cubeSnoc t true) ⟶ X₀ s) (m_R : ∀ t s, X_R (cubeSnoc t true) ⟶ X₀ s)
    (hm_L : ∀ j, g_L.f j = cubeMatrix m_L so shift j so₀ shift₀ j)
    (hm_R : ∀ j, g_R.f j = cubeMatrix m_R so shift j so₀ shift₀ j)
    (α : ∀ t, X_L (cubeSnoc t false) ≅ X_R (cubeSnoc t false))
    (hα : IsCubeHom (X := fun t => X_L (cubeSnoc t false))
      (X' := fun t => X_R (cubeSnoc t false))
      (fun t t' => e_L (cubeSnoc t false) (cubeSnoc t' false))
      (fun t t' => e_R (cubeSnoc t false) (cubeSnoc t' false)) (fun t => (α t).hom))
    (hΨ : ∀ t s, e_L (cubeSnoc t false) (cubeSnoc t true) ≫ m_L t s
      = (α t).hom ≫ e_R (cubeSnoc t false) (cubeSnoc t true) ≫ m_R t s)
    (lo_L lo_R : LinearOrder (Fin (n + 1))) (so_L so_R : LinearOrder (Fin (n + 1) → Bool)) :
    Nonempty (HomotopyEquiv (cubeComplex e_L hL lo_L so_L shift)
      (cubeComplex e_R hR lo_R so_R shift)) := by
  refine nonempty_homotopyEquiv_cubeComplex_of_zigzag' hL hR lo so shift g_L g_R
    (cubeComplexMap (hL.face false) (hR.face false) hα lo so shift) hg_L hg_R
    ⟨HomotopyEquiv.ofIso (cubeComplexMapIso (hL.face false) (hR.face false) α hα lo so shift),
      rfl⟩
    (Homotopy.ofEq ?_) lo_L lo_R so_L so_R
  ext1 j
  refine (congrArg (cubeObjMap (X := fun t => X_L (cubeSnoc t false))
      (fun t => e_L (cubeSnoc t false) (cubeSnoc t true)) so shift j ≫ ·) (hm_L j)).trans
    (Eq.trans ?_ (congrArg (cubeObjMap (X := fun t => X_L (cubeSnoc t false))
      (fun t => (α t).hom) so shift j ≫ cubeObjMap (X := fun t => X_R (cubeSnoc t false))
      (fun t => e_R (cubeSnoc t false) (cubeSnoc t true)) so shift j ≫ ·) (hm_R j)).symm)
  refine (cubeObjMap_comp_cubeMatrix (X := fun t => X_L (cubeSnoc t false))
    (fun t => e_L (cubeSnoc t false) (cubeSnoc t true)) m_L so shift j so₀ shift₀ j).trans
    (Eq.trans ?_ ((congrArg (cubeObjMap (X := fun t => X_L (cubeSnoc t false))
        (fun t => (α t).hom) so shift j ≫ ·)
      (cubeObjMap_comp_cubeMatrix (X := fun t => X_R (cubeSnoc t false))
        (fun t => e_R (cubeSnoc t false) (cubeSnoc t true)) m_R so shift j so₀ shift₀ j)).trans
      (cubeObjMap_comp_cubeMatrix (X := fun t => X_L (cubeSnoc t false))
        (fun t => (α t).hom) _ so shift j so₀ shift₀ j)).symm)
  exact cubeMatrix_congr fun t _ s _ => hΨ t s

end Entries

section Three

variable {X_L X_R : (Fin 3 → Bool) → C} {e_L : ∀ s s', X_L s ⟶ X_L s'}
  {e_R : ∀ s s', X_R s ⟶ X_R s'} (hL : IsCommCube e_L) (hR : IsCommCube e_R) {W : C}

/-- **Invariance under the third Reidemeister move, from the second.**  Let `e_L` and `e_R` be
two commutative cubes with three coordinates.  Suppose that their faces where the last
coordinate is `0` both carry the data of invariance under the second Reidemeister move, with
the same object `W`, that their faces where the last coordinate is `1` are related by an
isomorphism of cubes `β`, and that the inclusions of `W` into the two vertices of height `1`
of the first faces, followed by the edges that change the last coordinate, agree through
`β`.  Then the formal complexes of `e_L` and `e_R` are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_cubeComplex_of_retractTwo
    (D_L : CubeRetractTwo (X := fun t => X_L (cubeSnoc t false))
      (fun t t' => e_L (cubeSnoc t false) (cubeSnoc t' false)) W)
    (D_R : CubeRetractTwo (X := fun t => X_R (cubeSnoc t false))
      (fun t t' => e_R (cubeSnoc t false) (cubeSnoc t' false)) W)
    (β : ∀ t : Fin 2 → Bool, X_L (cubeSnoc t true) ≅ X_R (cubeSnoc t true))
    (hβ : IsCubeHom (X := fun t => X_L (cubeSnoc t true)) (X' := fun t => X_R (cubeSnoc t true))
      (fun t t' => e_L (cubeSnoc t true) (cubeSnoc t' true))
      (fun t t' => e_R (cubeSnoc t true) (cubeSnoc t' true)) (fun t => (β t).hom))
    (h₀₁ : D_L.F₀₁ ≫ e_L (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) ≫
        (β ![false, true]).hom
      = D_R.F₀₁ ≫ e_R (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true))
    (h₁₀ : D_L.F₁₀ ≫ e_L (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) ≫
        (β ![true, false]).hom
      = D_R.F₁₀ ≫ e_R (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true))
    (lo_L lo_R : LinearOrder (Fin 3)) (so_L so_R : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex e_L hL lo_L so_L shift)
      (cubeComplex e_R hR lo_R so_R shift)) := by
  obtain ⟨shift₀, rfl⟩ : ∃ shift₀, shift = shift₀ + 1 := ⟨shift - 1, (sub_add_cancel _ _).symm⟩
  have he₀ : IsCommCube (X := fun _ : Fin 0 → Bool => W) (fun _ _ => 𝟙 W) :=
    fun _ _ _ _ _ _ _ _ => rfl
  let so₀ : LinearOrder (Fin 0 → Bool) :=
    LinearOrder.lift' (fun _ => (0 : ℕ)) (Function.injective_of_subsingleton _)
  let so : LinearOrder (Fin 2 → Bool) :=
    LinearOrder.lift' (Fintype.equivFin (Fin 2 → Bool)) (Equiv.injective _)
  let E_L := D_L.homotopyEquiv he₀ (hL.face false) inferInstance so₀ shift₀ so ![]
  let E_R := D_R.homotopyEquiv he₀ (hR.face false) inferInstance so₀ shift₀ so ![]
  refine nonempty_homotopyEquiv_cubeComplex_of_entries he₀ inferInstance so₀ shift₀ hL hR
    inferInstance so (shift₀ + 1) E_L.hom E_R.hom ⟨E_L, rfl⟩ ⟨E_R, rfl⟩
    (cubeFromPoint ![] D_L.inclusion) (cubeFromPoint ![] D_R.inclusion) (fun j => rfl)
    (fun j => rfl) β hβ (fun s t => ?_) lo_L lo_R so_L so_R
  unfold cubeFromPoint
  rw [Category.assoc, Category.assoc]
  congr 1
  exact D_L.inclusion_comp_eq D_R
    (fun t => e_L (cubeSnoc t false) (cubeSnoc t true) ≫ (β t).hom)
    (fun t => e_R (cubeSnoc t false) (cubeSnoc t true)) h₀₁ h₁₀ t

/-- **Invariance under the second variant of the third Reidemeister move, from the second.**
Let `e_L` and `e_R` be two commutative cubes with three coordinates.  Suppose that their faces
where the last coordinate is `1` both carry the data of invariance under the second
Reidemeister move, with the same object `W`, that their faces where the last coordinate is
`0` are related by an isomorphism of cubes `α`, and that the edges that change the last
coordinate, followed by the retractions of the two vertices of height `1` of the second faces
onto `W`, agree through `α`.  Then the formal complexes of `e_L` and `e_R` are homotopy
equivalent. -/
theorem nonempty_homotopyEquiv_cubeComplex_of_retractTwo'
    (D_L : CubeRetractTwo (X := fun t => X_L (cubeSnoc t true))
      (fun t t' => e_L (cubeSnoc t true) (cubeSnoc t' true)) W)
    (D_R : CubeRetractTwo (X := fun t => X_R (cubeSnoc t true))
      (fun t t' => e_R (cubeSnoc t true) (cubeSnoc t' true)) W)
    (α : ∀ t : Fin 2 → Bool, X_L (cubeSnoc t false) ≅ X_R (cubeSnoc t false))
    (hα : IsCubeHom (X := fun t => X_L (cubeSnoc t false))
      (X' := fun t => X_R (cubeSnoc t false))
      (fun t t' => e_L (cubeSnoc t false) (cubeSnoc t' false))
      (fun t t' => e_R (cubeSnoc t false) (cubeSnoc t' false)) (fun t => (α t).hom))
    (h₀₁ : e_L (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) ≫ D_L.G₀₁
      = (α ![false, true]).hom ≫
        e_R (cubeSnoc ![false, true] false) (cubeSnoc ![false, true] true) ≫ D_R.G₀₁)
    (h₁₀ : e_L (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) ≫ D_L.G₁₀
      = (α ![true, false]).hom ≫
        e_R (cubeSnoc ![true, false] false) (cubeSnoc ![true, false] true) ≫ D_R.G₁₀)
    (lo_L lo_R : LinearOrder (Fin 3)) (so_L so_R : LinearOrder (Fin 3 → Bool)) (shift : ℤ) :
    Nonempty (HomotopyEquiv (cubeComplex e_L hL lo_L so_L shift)
      (cubeComplex e_R hR lo_R so_R shift)) := by
  obtain ⟨shift₀, rfl⟩ : ∃ shift₀, shift = shift₀ + 1 := ⟨shift - 1, (sub_add_cancel _ _).symm⟩
  have he₀ : IsCommCube (X := fun _ : Fin 0 → Bool => W) (fun _ _ => 𝟙 W) :=
    fun _ _ _ _ _ _ _ _ => rfl
  let so₀ : LinearOrder (Fin 0 → Bool) :=
    LinearOrder.lift' (fun _ => (0 : ℕ)) (Function.injective_of_subsingleton _)
  let so : LinearOrder (Fin 2 → Bool) :=
    LinearOrder.lift' (Fintype.equivFin (Fin 2 → Bool)) (Equiv.injective _)
  let E_L := D_L.homotopyEquiv he₀ (hL.face true) inferInstance so₀ shift₀ so ![]
  let E_R := D_R.homotopyEquiv he₀ (hR.face true) inferInstance so₀ shift₀ so ![]
  refine nonempty_homotopyEquiv_cubeComplex_of_entries' he₀ inferInstance so₀ shift₀ hL hR
    inferInstance so (shift₀ + 1) E_L.inv E_R.inv ⟨E_L.symm, rfl⟩ ⟨E_R.symm, rfl⟩
    (cubeToPoint ![] D_L.retraction) (cubeToPoint ![] D_R.retraction) (fun j => rfl)
    (fun j => rfl) α hα (fun t s => ?_) lo_L lo_R so_L so_R
  unfold cubeToPoint
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  exact D_L.comp_retraction_eq D_R (fun t => e_L (cubeSnoc t false) (cubeSnoc t true))
    (fun t => (α t).hom ≫ e_R (cubeSnoc t false) (cubeSnoc t true))
    (h₀₁.trans (Category.assoc _ _ _).symm) (h₁₀.trans (Category.assoc _ _ _).symm) t

end Three

end BarNatan
