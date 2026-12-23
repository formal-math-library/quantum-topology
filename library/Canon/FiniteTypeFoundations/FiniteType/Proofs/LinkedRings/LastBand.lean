/-
The last band under a braid which keeps its place.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.BraidMaps
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.TreeDoubling
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.Substitution

/-!
# The last band

A braid which keeps the last position is natural in the last band, and with the last strand
doubled it is the same braid with the last band a product.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.lastMap`: a pure braid at the last band.

## Main results

* `FiniteTypeFoundations.LinkedRings.lastMap_naturality`, `lastMap_doubleLast`, `lastMap_clasp`.
-/

open CategoryTheory MonoidalCategory
open Canon (BraidGroup)
open Canon.BraidGroup (toPerm natGen inclusion doubleLast)

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {m : ℕ} {L : List C}

/-- The endomorphism of the bands and a last one given by a pure braid. -/
def lastMap (x : BraidGroup (m + 1)) (L : List C) (t : C) :
    prodList L ⊗ t ⟶ prodList L ⊗ t :=
  (lastIso L t).inv ≫ pureMap x (L ++ [t]) ≫ (lastIso L t).hom

theorem Crosses.lastMap_eq {x : BraidGroup (m + 1)} {t : C} {φ : prodList L ⊗ t ⟶ prodList L ⊗ t}
    (h : Crosses x (L ++ [t]) (L ++ [t]) ((lastIso L t).hom ≫ φ ≫ (lastIso L t).inv)) :
    lastMap x L t = φ := by
  simp [lastMap, h.pureMap_eq]

theorem crosses_lastMap {x : BraidGroup (m + 1)} (hx : toPerm x = 1) (hL : L.length = m) (t : C) :
    Crosses x (L ++ [t]) (L ++ [t])
      ((lastIso L t).hom ≫ lastMap x L t ≫ (lastIso L t).inv) := by
  simpa [lastMap] using crosses_pureMap hx (L := L ++ [t]) (by simp [hL])

theorem lastMap_mul {x y : BraidGroup (m + 1)} (hx : toPerm x = 1) (hy : toPerm y = 1)
    (hL : L.length = m) (t : C) : lastMap (x * y) L t = lastMap y L t ≫ lastMap x L t := by
  simp [lastMap, pureMap_mul hx hy (L := L ++ [t]) (by simp [hL])]

theorem lastMap_one (hL : L.length = m) (t : C) :
    lastMap (1 : BraidGroup (m + 1)) L t = 𝟙 _ := by
  simp [lastMap, pureMap_one (n := m + 1) (L := L ++ [t]) (by simp [hL])]

theorem lastMap_comp_inv {x : BraidGroup (m + 1)} (hx : toPerm x = 1) (hL : L.length = m)
    (t : C) : lastMap x L t ≫ lastMap x⁻¹ L t = 𝟙 _ ∧ lastMap x⁻¹ L t ≫ lastMap x L t = 𝟙 _ := by
  have hi : toPerm x⁻¹ = 1 := by rw [map_inv, hx, inv_one]
  constructor
  · rw [← lastMap_mul hi hx hL, inv_mul_cancel, lastMap_one hL]
  · rw [← lastMap_mul hx hi hL, mul_inv_cancel, lastMap_one hL]

/-- A braid away from the last band is a whisker. -/
theorem lastMap_inclusion {y : BraidGroup m} (hy : toPerm y = 1) (hL : L.length = m) (t : C) :
    lastMap (inclusion m.le_succ y) L t = pureMap y L ▷ t :=
  ((crosses_pureMap hy hL).append_last t).lastMap_eq

/-- Conjugation by a braid away from the last band. -/
theorem exists_lastMap_conj (b : BraidGroup m) {z : BraidGroup (m + 1)} (hz : toPerm z = 1)
    (hL : L.length = m) : ∃ (M : List C) (f : prodList L ⟶ prodList M)
      (g : prodList M ⟶ prodList L), M.length = m ∧ f ≫ g = 𝟙 _ ∧ ∀ t,
        lastMap (inclusion m.le_succ b * z * (inclusion m.le_succ b)⁻¹) L t =
          f ▷ t ≫ lastMap z M t ≫ g ▷ t := by
  obtain ⟨M, f, hM, hf⟩ := exists_crosses b⁻¹ hL
  obtain ⟨g, hg, hfg, -⟩ := hf.exists_inv hM
  rw [inv_inv] at hg
  refine ⟨M, f, g, hM, hfg, fun t => Crosses.lastMap_eq ?_⟩
  have h := (((hf.append_last t).mul (crosses_lastMap hz hM t)).mul (hg.append_last t))
  rw [map_inv, ← mul_assoc] at h
  simpa using h

/-- A natural family of isomorphisms which a braid gives at the last band, with its double. -/
private structure LastFamily (x : BraidGroup (m + 1)) (L M : List C) where
  φ : ∀ t, prodList L ⊗ t ≅ prodList M ⊗ t
  natural : ∀ {s t : C} (h : s ⟶ t),
    (φ s).hom ≫ prodList M ◁ h = prodList L ◁ h ≫ (φ t).hom
  crosses : ∀ t, Crosses x (L ++ [t]) (M ++ [t])
    ((lastIso L t).hom ≫ (φ t).hom ≫ (lastIso M t).inv)
  crosses_double : ∀ a t, Crosses (doubleLast m x) (L ++ [a] ++ [t]) (M ++ [a] ++ [t])
    ((lastTwoIso L a t).hom ≫ (φ (a ⊗ t)).hom ≫ (lastTwoIso M a t).inv)

private def HasFamilies (C' : Type u) [Category.{v} C'] [MonoidalCategory C'] [BraidedCategory C']
    (x : BraidGroup (m + 1)) : Prop :=
  ∀ L : List C', L.length = m → ∃ M, M.length = m ∧ Nonempty (LastFamily x L M)

omit [BraidedCategory C] in
private theorem inclusion_aux {X Y A T P Q : C} (e : P ≅ X ⊗ A) (e' : Q ≅ Y ⊗ A) (f : X ⟶ Y) :
    (e.hom ≫ f ▷ A ≫ e'.inv) ▷ T =
      (whiskerRightIso e T ≪≫ α_ X A T).hom ≫ f ▷ (A ⊗ T) ≫
        (whiskerRightIso e' T ≪≫ α_ Y A T).inv := by
  simp

private theorem hasFamilies_inclusion (b : BraidGroup m) :
    HasFamilies C (inclusion m.le_succ b) := fun L hL => by
  obtain ⟨M, f, hM, hf⟩ := exists_crosses b hL
  obtain ⟨g, -, hfg, hgf⟩ := hf.exists_inv hM
  let i : prodList L ≅ prodList M := ⟨f, g, hfg, hgf⟩
  refine ⟨M, hM, ⟨⟨fun t => whiskerRightIso i t,
    fun h => (whisker_exchange f h).symm, fun t => hf.append_last t, fun a t => ?_⟩⟩⟩
  rw [Canon.BraidGroup.doubleLast_inclusion]
  have h := (hf.append_last a).append_last t
  rw [inclusion_aux] at h
  simpa [lastTwoIso] using h

private theorem hasFamilies_mul {x y : BraidGroup (m + 1)}
    (hy' : toPerm y (Fin.last m) = Fin.last m) (hx : HasFamilies C x) (hy : HasFamilies C y) :
    HasFamilies C (x * y) := fun L hL => by
  obtain ⟨M, hM, ⟨F⟩⟩ := hy L hL
  obtain ⟨N, hN, ⟨G⟩⟩ := hx M hM
  refine ⟨N, hN, ⟨⟨fun t => F.φ t ≪≫ G.φ t, fun h => ?_, fun t => ?_, fun a t => ?_⟩⟩⟩
  · simp only [Iso.trans_hom, Category.assoc, G.natural]
    rw [← Category.assoc, F.natural, Category.assoc]
  · simpa using (F.crosses t).mul (G.crosses t)
  · rw [Canon.BraidGroup.doubleLast_mul x hy']
    simpa using (F.crosses_double a t).mul (G.crosses_double a t)

/-- A braid carried by an isomorphism is undone by the inverse. -/
theorem Crosses.inv_iso {n : ℕ} {x : BraidGroup n} {L M : List C}
    (e : prodList L ≅ prodList M) (h : Crosses x L M e.hom) (hM : M.length = n) :
    Crosses x⁻¹ M L e.inv := by
  obtain ⟨g, hg, hfg, -⟩ := h.exists_inv hM
  have : g = e.inv := by simpa using congrArg (e.inv ≫ ·) hfg
  rwa [this] at hg

private theorem monodromy_tensor (q a t : C) :
    (α_ q a t).inv ≫ (β_ q a).hom ▷ t ≫ (α_ a q t).hom ≫ a ◁ Pivotal.monodromy q t ≫
      (α_ a q t).inv ≫ (β_ a q).hom ▷ t ≫ (α_ q a t).hom = Pivotal.monodromy q (a ⊗ t) := by
  simp only [Pivotal.monodromy, BraidedCategory.braiding_tensor_right_hom,
    BraidedCategory.braiding_tensor_left_hom]
  simp

/-- The clasp of the last two strands. -/
private def claspFamily (L : List C) (q : C) : LastFamily
    (natGen (L.length + 2) L.length ^ 2) (L ++ [q]) (L ++ [q]) where
  φ t := whiskerRightIso (lastIso L q) t ≪≫ α_ _ q t ≪≫
    whiskerLeftIso (prodList L) (β_ q t ≪≫ β_ t q) ≪≫
      (α_ _ q t).symm ≪≫ whiskerRightIso (lastIso L q).symm t
  natural {s t} h := by
    have e : q ◁ h ≫ Pivotal.monodromy q t = Pivotal.monodromy q s ≫ q ◁ h := by
      simp only [Pivotal.monodromy, Category.assoc]
      rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left]
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
      Category.assoc]
    symm
    calc _ = (lastIso L q).hom ▷ s ⊗≫ prodList L ◁ (q ◁ h ≫ Pivotal.monodromy q t) ⊗≫
          (lastIso L q).inv ▷ t := by
          rw [← Category.assoc, whisker_exchange]
          simp only [Pivotal.monodromy]
          monoidal
      _ = (lastIso L q).hom ▷ s ⊗≫ prodList L ◁ Pivotal.monodromy q s ⊗≫
          ((prodList L ⊗ q) ◁ h ≫ (lastIso L q).inv ▷ t) := by rw [e]; monoidal
      _ = _ := by
          rw [whisker_exchange]
          simp only [Pivotal.monodromy]
          monoidal
  crosses t := by
    have h := (crosses_lastTwo L q t).mul (crosses_lastTwo L t q)
    rw [← pow_two] at h
    simpa [lastTwoIso] using h
  crosses_double a t := by
    rw [Canon.BraidGroup.doubleLast_natGen_sq]
    have hs : ∀ x y : C, Crosses (natGen (L.length + 3) L.length) (L ++ [x] ++ [y] ++ [t])
        (L ++ [y] ++ [x] ++ [t]) ((lastIso (L ++ [x] ++ [y]) t).hom ≫
          ((lastTwoIso L x y).hom ≫ prodList L ◁ (β_ x y).hom ≫ (lastTwoIso L y x).inv) ▷ t ≫
            (lastIso (L ++ [y] ++ [x]) t).inv) := fun x y => by
      rw [← Canon.BraidGroup.inclusion_natGen (L.length + 2).le_succ
        (show L.length < L.length + 2 - 1 by omega)]
      exact (crosses_lastTwo L x y).append_last t
    have hu := crosses_lastTwo (L ++ [a]) q t
    have hu' := crosses_lastTwo (L ++ [a]) t q
    rw [List.length_append, List.length_singleton] at hu hu'
    have h := ((hs q a).mul ((hu.mul hu').mul (hs a q)))
    rw [← pow_two] at h
    refine (congrArg (Crosses _ _ _) ?_).mp h
    simp only [lastTwoIso, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, comp_whiskerRight,
      Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc]
    calc _ = (lastIso (L ++ [q] ++ [a]) t).hom ≫ (lastIso (L ++ [q]) a).hom ▷ t ⊗≫
          (lastIso L q).hom ▷ (a ⊗ t) ⊗≫ prodList L ◁ (β_ q a).hom ▷ t ⊗≫
            ((lastIso L a).inv ▷ (q ⊗ t) ≫ (prodList (L ++ [a]) ◁ Pivotal.monodromy q t ≫
              (lastIso L a).hom ▷ (q ⊗ t))) ⊗≫ prodList L ◁ (β_ a q).hom ▷ t ⊗≫
            (lastIso L q).inv ▷ (a ⊗ t) ⊗≫
            (lastIso (L ++ [q]) a).inv ▷ t ≫ (lastIso (L ++ [q] ++ [a]) t).inv := by
          simp only [Pivotal.monodromy]
          monoidal
      _ = (lastIso (L ++ [q] ++ [a]) t).hom ≫ (lastIso (L ++ [q]) a).hom ▷ t ⊗≫
          (lastIso L q).hom ▷ (a ⊗ t) ⊗≫ prodList L ◁ ((α_ q a t).inv ≫ (β_ q a).hom ▷ t ≫
            (α_ a q t).hom ≫ a ◁ Pivotal.monodromy q t ≫ (α_ a q t).inv ≫ (β_ a q).hom ▷ t ≫
              (α_ q a t).hom) ⊗≫ (lastIso L q).inv ▷ (a ⊗ t) ⊗≫
            (lastIso (L ++ [q]) a).inv ▷ t ≫ (lastIso (L ++ [q] ++ [a]) t).inv := by
          rw [whisker_exchange, inv_hom_whiskerRight_assoc]
          monoidal
      _ = _ := by
          rw [monodromy_tensor]
          simp only [Pivotal.monodromy]
          monoidal

private theorem hasFamilies_clasp (k : ℕ) :
    HasFamilies C (natGen (k + 2) k ^ 2) ∧ HasFamilies C (natGen (k + 2) k ^ 2)⁻¹ := by
  constructor <;> intro L' hL'
  all_goals
    obtain ⟨L, q, rfl⟩ := (List.eq_nil_or_concat' L').resolve_left (by rintro rfl; simp at hL')
    obtain rfl : L.length = k := by simpa using hL'
  · exact ⟨_, hL', ⟨claspFamily L q⟩⟩
  · have hlen : ∀ t : C, (L ++ [q] ++ [t]).length = L.length + 2 := fun t => by simp
    refine ⟨_, hL', ⟨⟨fun t => ((claspFamily L q).φ t).symm, fun {s t} h => ?_,
      fun t => ?_, fun a t => ?_⟩⟩⟩
    · rw [← cancel_epi ((claspFamily L q).φ s).hom, ← Category.assoc ((claspFamily L q).φ s).hom,
        Iso.symm_hom, Iso.symm_hom, Iso.hom_inv_id, Category.id_comp, ← Category.assoc,
        (claspFamily L q).natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · simpa using Crosses.inv_iso (lastIso _ t ≪≫ (claspFamily L q).φ t ≪≫ (lastIso _ t).symm)
        (by simpa using (claspFamily L q).crosses t) (hlen t)
    · rw [Canon.BraidGroup.doubleLast_inv
        (by rw [Canon.BraidGroup.toPerm_natGen_sq]; rfl)]
      simpa using Crosses.inv_iso
        (lastTwoIso _ a t ≪≫ (claspFamily L q).φ (a ⊗ t) ≪≫ (lastTwoIso _ a t).symm)
        (by simpa using (claspFamily L q).crosses_double a t) (by simp)

private theorem hasFamilies {x : BraidGroup (m + 1)}
    (hx : toPerm x (Fin.last m) = Fin.last m) : HasFamilies C x := by
  refine (Canon.BraidGroup.keepLast_induction
    (C := fun x => HasFamilies C x ∧ HasFamilies C x⁻¹)
    (fun b => ⟨hasFamilies_inclusion b, map_inv (inclusion m.le_succ) b ▸ hasFamilies_inclusion _⟩)
    (fun hm => ?_) (fun x y hx hy hx' hy' => ⟨hasFamilies_mul hy hx'.1 hy'.1, ?_⟩)
    (fun x _ h => ⟨h.2, (inv_inv x).symm ▸ h.1⟩) hx).1
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact hasFamilies_clasp k
  · rw [mul_inv_rev]
    exact hasFamilies_mul (by rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hx])
      hy'.2 hx'.2

/-- The families of a pure braid are its maps at the last band. -/
private theorem exists_family {x : BraidGroup (m + 1)} (hx : toPerm x = 1) (hL : L.length = m) :
    ∃ F : LastFamily x L L, ∀ t, lastMap x L t = (F.φ t).hom := by
  obtain ⟨M, -, ⟨F⟩⟩ := hasFamilies (C := C) (by rw [hx]; rfl) L hL
  obtain rfl : L = M := List.append_cancel_right
    ((crosses_lastMap hx hL (𝟙_ C)).target_eq (F.crosses (𝟙_ C)))
  exact ⟨F, fun t => (F.crosses t).lastMap_eq⟩

/-- **A pure braid is natural in the last band.** -/
theorem lastMap_naturality {x : BraidGroup (m + 1)} (hx : toPerm x = 1) (hL : L.length = m)
    {s t : C} (h : s ⟶ t) :
    lastMap x L s ≫ prodList L ◁ h = prodList L ◁ h ≫ lastMap x L t := by
  obtain ⟨F, hF⟩ := exists_family hx hL
  rw [hF, hF]
  exact F.natural h

/-- The double at the last band is the braid at a product of two bands. -/
theorem lastMap_doubleLast {x : BraidGroup (m + 1)} (hx : toPerm x = 1) (hL : L.length = m)
    (a t : C) : lastMap (doubleLast m x) (L ++ [a]) t =
      (lastIso L a).hom ▷ t ≫ (α_ _ a t).hom ≫ lastMap x L (a ⊗ t) ≫
        (α_ _ a t).inv ≫ (lastIso L a).inv ▷ t := by
  obtain ⟨F, hF⟩ := exists_family hx hL
  rw [hF]
  exact Crosses.lastMap_eq (by simpa [lastTwoIso] using F.crosses_double a t)

/-- The clasp of the last two strands is a double braiding. -/
theorem lastMap_clasp (L : List C) (q t : C) :
    lastMap (natGen (L.length + 2) L.length ^ 2) (L ++ [q]) t =
      (lastIso L q).hom ▷ t ≫ (α_ _ q t).hom ≫ prodList L ◁ Pivotal.monodromy q t ≫
        (α_ _ q t).inv ≫ (lastIso L q).inv ▷ t :=
  ((claspFamily L q).crosses t).lastMap_eq.trans (by simp [claspFamily, Pivotal.monodromy])

end FiniteTypeFoundations.LinkedRings

end
