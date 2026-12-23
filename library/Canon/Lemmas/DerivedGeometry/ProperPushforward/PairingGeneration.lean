import Canon.Lemmas.DerivedGeometry.ProperPushforward.DualityExtension
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# A pairing that is bijective on generators is bijective

The objects at all shifts of which a pairing `M ↦ (M ⟶ q E) → (p M ⟶ r I)` is bijective form a
triangulated subcategory, closed under the colimits that `p` preserves. So a pairing that is
bijective at extended objects is bijective at every object that these build, in particular at the
structure sheaf of a graph in `X × Spec R`.

## Main results

* `ProperPushforward.pairingBijective`: the class of objects.
* `ProperPushforward.bijective_pairing_obj₂`: the five lemma.
* `ProperPushforward.isClosedUnderColimitsOfShape_pairingBijective`: closure under colimits.
-/

namespace ProperPushforward

open CategoryTheory Limits Pretriangulated ZeroObject

variable {R : Type*} [CommRing R] {X K P Q : Type*}
  [Category* X] [Category* K] [Category* P] [Category* Q]
  [Preadditive P] [Preadditive Q] [Linear R P] [Linear R Q]
  {q : X ⥤ P} {r : K ⥤ Q} {Γ : X ⥤ K} {p : P ⥤ Q} [p.Additive] [p.Linear R]
  (bc : q ⋙ p ≅ Γ ⋙ r) {E : X} {I : K} (ε : Γ.obj E ⟶ I)

/-- Bijectivity of the pairing passes along isomorphisms. -/
theorem bijective_pairing_of_iso {M M' : P} (e : M ≅ M')
    (h : Function.Bijective (pairing (R := R) bc ε M)) :
    Function.Bijective (pairing (R := R) bc ε M') := by
  refine ⟨fun f g hfg => (cancel_epi e.hom).1 (h.1 ?_), fun w => ?_⟩
  · rw [pairing_naturality, pairing_naturality, hfg]
  · obtain ⟨f, hf⟩ := h.2 (p.map e.hom ≫ w)
    refine ⟨e.inv ≫ f, ?_⟩
    rw [pairing_naturality, hf, ← Category.assoc, ← p.map_comp, e.inv_hom_id, p.map_id,
      Category.id_comp]

variable [HasShift P ℤ]

/-- The objects at all shifts of which the pairing is bijective. -/
def pairingBijective : ObjectProperty P :=
  fun M => ∀ n : ℤ, Function.Bijective (pairing (R := R) bc ε (M⟦n⟧))

instance : (pairingBijective (R := R) bc ε).IsClosedUnderIsomorphisms where
  of_iso e h n := bijective_pairing_of_iso bc ε ((shiftFunctor P n).mapIso e) (h n)

/-- The class is closed under shifts. -/
theorem pairingBijective_shift {M : P} (h : pairingBijective (R := R) bc ε M) (m : ℤ) :
    pairingBijective (R := R) bc ε (M⟦m⟧) := fun n =>
  bijective_pairing_of_iso bc ε ((shiftFunctorAdd P m n).app M) (h (m + n))

/-- The class is closed under the colimits that `p` preserves. -/
theorem isClosedUnderColimitsOfShape_pairingBijective (J : Type*) [Category* J]
    [PreservesColimitsOfShape J p] :
    (pairingBijective (R := R) bc ε).IsClosedUnderColimitsOfShape J := by
  refine ⟨fun M hM n => ?_⟩
  obtain ⟨hM⟩ := hM
  have hc := isColimitOfPreserves (shiftFunctor P n) hM.isColimit
  have hpc := isColimitOfPreserves p hc
  have hj : ∀ j, Function.Bijective (pairing (R := R) bc ε ((hM.diag.obj j)⟦n⟧)) :=
    fun j => hM.prop_diag_obj j n
  refine ⟨fun f g hfg => hc.hom_ext fun j => (hj j).1 ?_, fun w => ?_⟩
  · exact (pairing_naturality bc ε _ f).trans
      ((congrArg _ hfg).trans (pairing_naturality bc ε _ g).symm)
  · choose f hf using fun j => (hj j).2 (p.map ((shiftFunctor P n).map (hM.ι.app j)) ≫ w)
    refine ⟨hc.desc ⟨q.obj E, ⟨f, fun i j a => ?_⟩⟩, hpc.hom_ext fun j => ?_⟩
    · refine (hj i).1 ?_
      dsimp
      rw [Category.comp_id, pairing_naturality, hf j, hf i, ← Category.assoc, ← p.map_comp,
        ← Functor.map_comp]
      exact congrArg (fun a => p.map ((shiftFunctor P n).map a) ≫ w) (hM.w a)
    · change p.map ((shiftFunctor P n).map (hM.ι.app j)) ≫ _ =
        p.map ((shiftFunctor P n).map (hM.ι.app j)) ≫ w
      exact (pairing_naturality bc ε _ _).symm.trans ((congrArg _ (hc.fac _ j)).trans (hf j))

variable [HasZeroObject P] [∀ n : ℤ, (shiftFunctor P n).Additive] [Pretriangulated P]
  [HasShift Q ℤ] [HasZeroObject Q] [∀ n : ℤ, (shiftFunctor Q n).Additive] [Pretriangulated Q]
  [p.CommShift ℤ] [p.IsTriangulated]

/-- The five lemma for the pairing. -/
theorem bijective_pairing_obj₂ {T : Triangle P} (hT : T ∈ distTriang P)
    (h₁ : Function.Bijective (pairing (R := R) bc ε T.obj₁))
    (h₁' : Function.Surjective (pairing (R := R) bc ε (T.obj₁⟦(1 : ℤ)⟧)))
    (h₃ : Function.Bijective (pairing (R := R) bc ε T.obj₃))
    (h₃' : Function.Injective (pairing (R := R) bc ε (T.obj₃⟦(-1 : ℤ)⟧))) :
    Function.Bijective (pairing (R := R) bc ε T.obj₂) := by
  have hT' := inv_rot_of_distTriang _ hT
  constructor
  · refine fun f g hfg => sub_eq_zero.1 ?_
    have hd : pairing (R := R) bc ε T.obj₂ (f - g) = 0 := by rw [map_sub, hfg, sub_self]
    generalize f - g = d at hd ⊢
    have hd₁ : T.mor₁ ≫ d = 0 :=
      h₁.1 (by rw [pairing_naturality, hd, comp_zero, map_zero])
    obtain ⟨a, ha⟩ := T.yoneda_exact₂ hT d hd₁
    obtain ⟨b, hb⟩ := (p.mapTriangle.obj T).rotate.yoneda_exact₂
      (rot_of_distTriang _ (p.map_distinguished _ hT)) (pairing (R := R) bc ε T.obj₃ a) (by
        change p.map T.mor₂ ≫ pairing (R := R) bc ε T.obj₃ a = 0
        rw [← pairing_naturality, ← ha, hd])
    obtain ⟨c, hc⟩ := h₁' ((p.commShiftIso (1 : ℤ)).hom.app _ ≫ b)
    have hac : a = T.mor₃ ≫ c := h₃.1 (hb.trans (by
      change (p.map T.mor₃ ≫ (p.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫ b = _
      rw [pairing_naturality, hc]
      exact Category.assoc _ _ _))
    have hw : T.mor₂ ≫ T.mor₃ = 0 := comp_distTriang_mor_zero₂₃ _ hT
    rw [ha, hac, reassoc_of% hw, zero_comp]
  · intro φ
    obtain ⟨a, ha⟩ := h₁.2 (p.map T.mor₁ ≫ φ)
    let δ : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
    have ha₁ : δ ≫ a = 0 := h₃' (by
      have hw : δ ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ hT'
      rw [pairing_naturality, ha, ← p.map_comp_assoc, hw, p.map_zero, zero_comp, map_zero])
    obtain ⟨b, hb⟩ : ∃ b : T.obj₂ ⟶ q.obj E, a = T.mor₁ ≫ b :=
      T.invRotate.yoneda_exact₂ hT' a ha₁
    obtain ⟨c, hc⟩ := (p.mapTriangle.obj T).yoneda_exact₂ (p.map_distinguished _ hT)
      (φ - pairing (R := R) bc ε T.obj₂ b) (by
        change p.map T.mor₁ ≫ (φ - _) = 0
        rw [Preadditive.comp_sub, ← ha, ← pairing_naturality, hb]
        exact sub_self _)
    obtain ⟨c, rfl⟩ := h₃.2 c
    refine ⟨b + T.mor₂ ≫ c, ?_⟩
    change φ - pairing (R := R) bc ε T.obj₂ b = p.map T.mor₂ ≫ _ at hc
    rw [map_add, pairing_naturality, ← hc, add_sub_cancel]

instance : (pairingBijective (R := R) bc ε).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun n =>
    have hz : IsZero ((0 : P)⟦n⟧) := (shiftFunctor P n).map_isZero (isZero_zero P)
    ⟨fun _ _ _ => hz.eq_of_src _ _, fun _ => ⟨0, (p.map_isZero hz).eq_of_src _ _⟩⟩⟩
  isStableUnderShiftBy m := ⟨fun _ h => pairingBijective_shift bc ε h m⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n => by
    refine bijective_pairing_obj₂ bc ε (Triangle.shift_distinguished T hT n) (h₁ n) ?_ (h₃ n) ?_
    · exact (bijective_pairing_of_iso bc ε ((shiftFunctorAdd P n 1).app T.obj₁) (h₁ (n + 1))).2
    · exact (bijective_pairing_of_iso bc ε ((shiftFunctorAdd P n (-1)).app T.obj₃)
        (h₃ (n + -1))).1

end ProperPushforward
