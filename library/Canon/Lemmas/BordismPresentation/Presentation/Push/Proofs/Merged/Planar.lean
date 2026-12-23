/-
Planar loops of merged states as merged cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Forward
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Exchanged
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Separation

/-!
# Planar loops of merged states

The twists of segments of the ends of a sorted merged state separate into those of the newest
component and those of the state behind, and exchanges of pairs carry such twists to such twists.
So they are merged cells once those of a component are twists of it.

## Main results

* `Push.isMergedCell_endsHom`, `Push.IsPlanar.isMergedCell`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

/-- A cell of the first factor, read behind it. -/
theorem twist_read {B : Type*} [Bicategory B] {o : B} {S U X P : o ⟶ o} (C : U ≅ S ≫ X)
    (M : X ≅ P) (x : S ⟶ S) :
    (C ≪≫ whiskerLeftIso S M).inv ≫ (C.hom ≫ x ▷ X ≫ C.inv) ≫ (C ≪≫ whiskerLeftIso S M).hom =
      x ▷ P := by
  simp [← whisker_exchange]

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {hR : D.IsRibbon}
  {h : D.RigidityLaw}

/-- **Twists of segments of the ends of a merged state are merged cells.** -/
theorem isMergedCell_endsHom (hl : HasLayerLaws.{w, v, u₁, u} D) (he : HasEndsLaws.{w, v, u₁, u} D)
    (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
    (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
      (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
    (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h)
    (hspan : ∀ (q g : ℕ) (ps : List (Fin q × Fin q)),
      (segments D (constNest (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1})))).map
          (componentFront h q g ps) ≤
        (componentTwists D hR g).map
          (afterHom (surface D g) ((⟨q, PUnit.unit, ps⟩ : State.{u} []).value D))) :
    ∀ (q : ℕ) (l : List (Fin q))
      {x : Aut (Forest.openForest D.mul D.unit q
        (endsColouring (loopsOf l) (L := ([] : List PUnit.{u + 1})) PUnit.unit))},
      x ∈ segments D (endsColouring (loopsOf l) (L := ([] : List PUnit.{u + 1})) PUnit.unit) →
      IsMergedCell D h (IsStandardCell D hR) (⟨q, PUnit.unit, loopsOf l⟩ : State.{u} [])
        ⟨q, PUnit.unit, loopsOf l⟩ (endsHom D (loopsOf l) PUnit.unit x).hom := by
  intro q
  induction q with
  | zero =>
    intro l x hx
    cases l with
    | cons c => exact c.elim0
    | nil =>
      obtain rfl : x = 1 := Subgroup.mem_bot.1 hx
      rw [map_one]
      exact isMergedCell_id fun p hp => (List.not_mem_nil hp).elim
  | succ q ih =>
    have transfer : ∀ {l m : List (Fin (q + 1))},
        Relation.ReflTransGen (fun a b => ∃ μ, Swaps D a b μ) l m →
        (∀ {x}, x ∈ segments D (endsColouring (loopsOf m) (L := ([] : List PUnit.{u + 1}))
            PUnit.unit) →
          IsMergedCell D h (IsStandardCell D hR) (⟨q + 1, PUnit.unit, loopsOf m⟩ : State.{u} [])
            ⟨q + 1, PUnit.unit, loopsOf m⟩ (endsHom D (loopsOf m) PUnit.unit x).hom) →
        ∀ {x}, x ∈ segments D (endsColouring (loopsOf l) (L := ([] : List PUnit.{u + 1}))
            PUnit.unit) →
          IsMergedCell D h (IsStandardCell D hR) (⟨q + 1, PUnit.unit, loopsOf l⟩ : State.{u} [])
            ⟨q + 1, PUnit.unit, loopsOf l⟩ (endsHom D (loopsOf l) PUnit.unit x).hom := by
      intro l m hp hm
      induction hp using Relation.ReflTransGen.head_induction_on with
      | refl => exact hm
      | head hμ _ ih' =>
        intro x hx
        obtain ⟨μ, hμ⟩ := hμ
        obtain ⟨x', hx', e⟩ := hμ.pairSwap.exists_segments_pairsCell hl he hx
        obtain ⟨hk, hk'⟩ := hμ.pairSwap.isMergedCell hR h hnat hinv hsame
        have hh := hk.comp ((ih' hx').comp hk')
        rwa [← Category.assoc, ← e, Category.assoc, Iso.hom_inv_id, Category.comp_id] at hh
    suffices sorted : ∀ (g : ℕ) (k : List (Fin q))
        {x : EndsAut D (⟨q + 1, PUnit.unit, loops q g ++ olderPairs (loopsOf k)⟩ : State.{u} [])},
        x ∈ segments D (endsColouring (loops q g ++ olderPairs (loopsOf k))
          (L := ([] : List PUnit.{u + 1})) PUnit.unit) →
        IsMergedCell D h (IsStandardCell D hR)
          (⟨q + 1, PUnit.unit, loops q g ++ olderPairs (loopsOf k)⟩ : State.{u} [])
          ⟨q + 1, PUnit.unit, loops q g ++ olderPairs (loopsOf k)⟩
          (endsHom D (loops q g ++ olderPairs (loopsOf k)) (L := []) PUnit.unit x).hom by
      intro l
      refine fun hx => transfer (exists_swaps_of_perm (perm_sorted l)) ?_ hx
      rw [← loopsOf_sorted]
      exact fun hx => sorted _ _ hx
    intro g k x hx
    have hsep := exists_component_separation hl h he g q (loopsOf k) hx
    let C := componentState.{w, v, u₁, u} D h g ⟨q, PUnit.unit, loopsOf k⟩
    let H : Subgroup (Aut (surface D g ≫ (⟨q, PUnit.unit, loopsOf k⟩ : State.{u} []).value D)) :=
      { carrier := {z |
          IsMergedCell D h (IsStandardCell D hR) _ _ (C.hom ≫ z.hom ≫ C.inv) ∧
            IsMergedCell D h (IsStandardCell D hR) _ _ (C.hom ≫ z.inv ≫ C.inv)}
        one_mem' := by
          have hi : IsMergedCell D h (IsStandardCell D hR) _ _ (C.hom ≫ 𝟙 _ ≫ C.inv) := by
            rw [Category.id_comp, Iso.hom_inv_id]
            refine isMergedCell_id fun p hp => ?_
            change p ∈ loops q g ++ olderPairs (loopsOf k) at hp
            rw [show loops q g ++ olderPairs (loopsOf k) =
              loopsOf (List.replicate g 0 ++ k.map Fin.succ) from loopsOf_sorted g k] at hp
            obtain ⟨c, -, rfl⟩ := List.mem_map.1 hp
            rfl
          exact ⟨hi, hi⟩
        mul_mem' := fun {a b} ha hb => ⟨
          (congrArg _ (show C.hom ≫ (a * b).hom ≫ C.inv =
            (C.hom ≫ b.hom ≫ C.inv) ≫ C.hom ≫ a.hom ≫ C.inv from by
              rw [show (a * b).hom = b.hom ≫ a.hom from rfl]
              simp only [Category.assoc, Iso.inv_hom_id_assoc])).mpr
              (hb.1.comp ha.1),
          (congrArg _ (show C.hom ≫ (a * b).inv ≫ C.inv =
            (C.hom ≫ a.inv ≫ C.inv) ≫ C.hom ≫ b.inv ≫ C.inv from by
              rw [show (a * b).inv = a.inv ≫ b.inv from rfl]
              simp only [Category.assoc, Iso.inv_hom_id_assoc])).mpr
              (ha.2.comp hb.2)⟩
        inv_mem' := fun {a} ha => ha.symm }
    have mem : carryHom C (endsHom D (loops q g ++ olderPairs (loopsOf k)) (L := []) PUnit.unit x)
        ∈ H := by
      refine (show _ ≤ H from sup_le ?_ ?_) hsep
      · refine le_trans (hspan q g (loopsOf k)) ?_
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨isMergedCell_sorted g g k k ?_, isMergedCell_sorted g g k k ?_⟩
        · exact (congrArg _ (twist_read C (mergedIso D h q k) y.hom)).mpr
            (.single (IsStandardCell.twist _ _ hy))
        · exact (congrArg _ (twist_read C (mergedIso D h q k) y.inv)).mpr
            (.single (IsStandardCell.twist (x := y⁻¹) _ _ (inv_mem hy)))
      · rintro _ ⟨y, hy, rfl⟩
        have hy' := ih k (inv_mem hy)
        rw [map_inv] at hy'
        exact ⟨(ih k hy).component g (by simp [C]), hy'.component g (by
          show (C.hom ≫ surface D g ◁
            (endsHom D (loopsOf k) (L := ([] : List PUnit.{u + 1})) PUnit.unit y).inv ≫ C.inv) ≫
              C.hom = _
          simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
          rfl)⟩
    have hx' := mem.1
    simp only [carryHom_hom, Category.assoc, Iso.hom_inv_id_assoc] at hx'
    rwa [Iso.hom_inv_id, Category.comp_id] at hx'

/-- **Planar loops of merged states are merged cells.** -/
theorem IsPlanar.isMergedCell (hl : HasLayerLaws.{w, v, u₁, u} D)
    (he : HasEndsLaws.{w, v, u₁, u} D)
    (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
    (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
      (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
    (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h)
    (hspan : ∀ (q g : ℕ) (ps : List (Fin q × Fin q)),
      (segments D (constNest (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1})))).map
          (componentFront h q g ps) ≤
        (componentTwists D hR g).map
          (afterHom (surface D g) ((⟨q, PUnit.unit, ps⟩ : State.{u} []).value D)))
    {s : State.{u} []} (hs : s.IsMerged) {z : s.value D ⟶ s.value D} (hz : IsPlanar D s z) :
    IsMergedCell D h (IsStandardCell D hR) s s z := by
  obtain ⟨q, c, ps⟩ := s
  obtain ⟨l, e⟩ := hs.exists_colours
  change List (Fin q) at l
  obtain rfl : ps = loopsOf l := e
  obtain ⟨x, hx, rfl⟩ := hz.exists_segments hl he
  exact isMergedCell_endsHom hl he hnat hinv hsame hspan q l hx

end BordismPresentation.Push
