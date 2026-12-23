import Canon.Lemmas.CategoryTheory.Monoidal.DoubleRightAdjoint
import Canon.Lemmas.CategoryTheory.Triangulated.AdjointResolutions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.ClosedActions

/-!
# Resolutions from a monoidal functor with two right adjoints

Let `p ⊣ q ⊣ r` be adjunctions between monoidal triangulated categories in which the compact objects
are those with duals, with `p` monoidal and `q` exact.  If `q 1` and `r 1` have duals, the objects
with compact image under `q` have resolutions and coresolutions by compact objects.

## Main results

* `CategoryTheory.Triangulated.hasResolutions_of_dual`
* `CategoryTheory.Triangulated.exists_hasCoresolutions_of_dual`
-/

universe w

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated MonoidalCategory CompactThick

variable {B Y : Type*} [Category* B] [Category* Y] [Preadditive B] [Preadditive Y]
  [HasZeroObject B] [HasZeroObject Y] [HasShift B ℤ] [HasShift Y ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [∀ n : ℤ, (shiftFunctor Y n).Additive]
  [Pretriangulated B] [Pretriangulated Y] [MonoidalCategory B] [MonoidalCategory Y]
  {p : Y ⥤ B} [p.Monoidal] {q : B ⥤ Y} {r : Y ⥤ B} [q.CommShift ℤ] [q.IsTriangulated]
  {t : TStructure B} {s : TStructure Y} (adj : p ⊣ q)

/-- The direct image of a pullback, by the projection formula. -/
noncomputable def pullPushIso (X : Y) [IsIso (adj.projectionMap X (𝟙_ B))] :
    q.obj (p.obj X) ≅ X ⊗ q.obj (𝟙_ B) :=
  q.mapIso (ρ_ _).symm ≪≫ (asIso (adj.projectionMap X (𝟙_ B))).symm

variable [∀ X M, IsIso (adj.projectionMap X M)]
  (hK : ∀ X : Y, factorsFiniteSums.{w} Y X ↔ ∃ X', Nonempty (ExactPairing X X'))
  (hL : ∀ (X X' : B) [ExactPairing X X'], factorsFiniteSums.{w} B X)
  (hq : ∀ M n, s.le n (q.obj M) ↔ t.le n M) (hp : ∀ M n, s.le n M → t.le n (p.obj M))
  (hq₁ : factorsFiniteSums.{w} Y (q.obj (𝟙_ B)))

include adj hK hL hq hp hq₁

/-- **Resolutions by compact objects** from a monoidal functor with a right adjoint. -/
theorem hasResolutions_of_dual [IsTriangulated Y] [HasCoproducts.{w} Y] [HasCoproducts.{w} B] :
    HasResolutions t (fun P => factorsFiniteSums.{w} B P ∧ t.le 0 P)
      ((factorsFiniteSums.{w} Y).inverseImage q) := by
  refine hasResolutions_of_adjunction adj hq (fun M hM => ?_) (fun M n h => (hq _ _).2 (hp _ _ h))
    fun M n hM h => ⟨(factorsFiniteSums.{w} B).le_shift n _ ?_,
      t.le_shift n n 0 (by ring) _ (hp _ _ h)⟩
  · obtain ⟨M', ⟨_⟩⟩ := (hK _).1 hM
    obtain ⟨V, ⟨_⟩⟩ := (hK _).1 hq₁
    let : ExactPairing (M ⊗ q.obj (𝟙_ B)) (V ⊗ M') := ExactPairing.tensor
    exact (hK _).2 ⟨V ⊗ M', ⟨exactPairingCongrLeft (pullPushIso adj M)⟩⟩
  · obtain ⟨M', ⟨_⟩⟩ := (hK _).1 hM
    let := Functor.Monoidal.mapExactPairing p M M'
    exact hL _ (p.obj M')

variable [BraidedCategory Y] [∀ M X, IsIso (adj.projectionMapRight M X)]
  (adj' : q ⊣ r) (hr₁ : ∃ X', Nonempty (ExactPairing (r.obj (𝟙_ Y)) X'))
  (hb : ∀ X, factorsFiniteSums.{w} B X → ∃ b, ∀ N, t.le b N → ∀ f : X ⟶ N, f = 0)

include adj' hr₁ hb in
/-- **Coresolutions by compact objects** from a monoidal functor with a right adjoint. -/
theorem exists_hasCoresolutions_of_dual [IsTriangulated B] [HasCoproducts.{w} Y]
    [HasCoproducts.{w} B]
    (hq' : ∀ M n, s.ge n (q.obj M) ↔ t.ge n M) {M : B} (hM : factorsFiniteSums.{w} Y (q.obj M)) :
    ∃ b, ∀ n, t.ge n M → HasCoresolutions t (fun P => factorsFiniteSums.{w} B P ∧
      ∀ N, t.le (-1) N → ∀ f : P ⟶ N, f = 0) b M := by
  have hr {X : Y} (hX : factorsFiniteSums.{w} Y X) : factorsFiniteSums.{w} B (r.obj X) := by
    obtain ⟨X', ⟨_⟩⟩ := (hK _).1 hX
    obtain ⟨P, ⟨_⟩⟩ := adj.exists_exactPairing_rightAdjoint adj' hr₁ X X'
    exact hL _ P
  obtain ⟨V, ⟨_⟩⟩ := (hK _).1 hq₁
  let := BraidedCategory.exactPairing_swap (q.obj (𝟙_ B)) V
  obtain ⟨b, hb⟩ := hb _ (hr hM)
  let K : ObjectProperty Y := fun X => factorsFiniteSums.{w} Y X ∧
    ∀ N, t.le b N → ∀ f : r.obj X ⟶ N, f = 0
  have : K.IsStableUnderRetracts :=
    { of_retract i h := ⟨(factorsFiniteSums.{w} Y).prop_of_retract i h.1, fun N hN f => by
        rw [← id_comp f, ← r.map_id, ← i.retract, r.map_comp, assoc, h.2 N hN (r.map i.r ≫ f),
          comp_zero]⟩ }
  refine ⟨-1 - b, fun n => hasCoresolutions_of_adjunction (K := K) adj' hq' (fun X hX => ⟨?_, ?_⟩)
    (fun X n hX => ?_) (fun X hX => ⟨?_, ?_⟩) ⟨hM, hb⟩⟩
  · obtain ⟨X', ⟨_⟩⟩ := (hK _).1 hX.1
    obtain ⟨i⟩ := adj.nonempty_comp_iso_tensorRight adj' V
    let j : q.obj (r.obj X) ≅ X ⊗ V := i.app X
    let : ExactPairing (X ⊗ V) (q.obj (𝟙_ B) ⊗ X') := ExactPairing.tensor
    exact (hK _).2 ⟨q.obj (𝟙_ B) ⊗ X', ⟨exactPairingCongrLeft j⟩⟩
  · obtain ⟨i⟩ := adj.nonempty_comp_iso_tensorRight adj' V
    obtain ⟨j⟩ := adj.nonempty_tensorRight_comp_iso adj' (q.obj (𝟙_ B)) V
    let e : r.obj (q.obj (r.obj X)) ≅ r.obj X ⊗ p.obj V := r.mapIso (i.app X) ≪≫ j.app X
    let := Functor.Monoidal.mapExactPairing p V (q.obj (𝟙_ B))
    intro N hN f
    have hN' : t.le b (N ⊗ p.obj (q.obj (𝟙_ B))) := (hq _ _).1 ((s.le b).prop_of_iso
      (pullPushIso adj (q.obj N) ≪≫ asIso (adj.projectionMapRight N (q.obj (𝟙_ B))))
        ((hq _ _).2 (hp _ _ ((hq _ _).2 hN))))
    have h (g : r.obj X ⊗ p.obj V ⟶ N) : g = 0 :=
      (tensorRightHomEquiv (r.obj X) (p.obj V) (p.obj (q.obj (𝟙_ B))) N).injective
        ((hX.2 _ hN' _).trans (hX.2 _ hN' _).symm)
    exact (cancel_epi e.inv).1 ((h _).trans (h _).symm)
  · refine (hq' _ _).2 ((t.isGE_iff_orthogonal (n - 1) n (by ring) _).2 fun Z f hZ => ?_).ge
    exact (adj'.homEquiv _ _).symm.injective
      ((s.zero_of_isLE_of_isGE _ (n - 1) n (by lia) ⟨(hq _ _).2 hZ.le⟩ ⟨hX⟩).trans
        (s.zero_of_isLE_of_isGE _ (n - 1) n (by lia) ⟨(hq _ _).2 hZ.le⟩ ⟨hX⟩).symm)
  · exact (factorsFiniteSums.{w} B).le_shift _ _ (hr hX.1)
  · intro N hN f
    have h := hX.2 _ (t.le_shift (-1) (-1 - b) b (by ring) N hN)
    exact ((shiftEquiv B (-1 - b)).symm.toAdjunction.homEquiv _ _).injective
      ((h _).trans (h _).symm)

end CategoryTheory.Triangulated
