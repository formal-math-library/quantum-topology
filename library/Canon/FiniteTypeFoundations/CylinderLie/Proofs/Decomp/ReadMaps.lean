/-
Morphisms of readable words.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.FramePlat
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.PlatReading
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Split.PairGadgets
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Pair.ReadingClass

/-!
# Morphisms with readings

A morphism reads one labelled list of ends to another when it is that of a word of slabs with a
reading from the one to the other.  Such morphisms compose and stand beside others.  Crossings,
rows of hooks and twisted caps have readings, and a morphism read from the pairs of the bottom
arcs to those of the top arcs presents a class.

## Main definitions

* `FiniteTypeFoundations.ReadsMap`: a morphism with a reading.

## Main results

* `FiniteTypeFoundations.ReadsMap.exists_presentsHom`: read morphisms present classes.
* `FiniteTypeFoundations.readsMap_braidMap`, `readsMap_gadgets`, `readsMap_capsList`.
-/

open CategoryTheory MonoidalCategory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath Gen)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

/-- The signs of an object. -/
abbrev signsOf (X : RibbonCat) : List Bool := X

variable {κ : Type*} [DecidableEq κ]

/-- A morphism which is that of a word read from the labelled ends `A` to `B`. -/
def ReadsMap {X Y : RibbonCat} (φ : X ⟶ Y) (A B : List (κ × Bool)) : Prop :=
  ∃ (W : List (Slab RibbonCat.sig)) (new : List κ) (Λ : κ → κ → ℤ)
    (h : IsPath (signsOf X) W (signsOf Y)),
    (show X ⟶ Y from ofWord W h) = φ ∧ Reads W A B new Λ ∧ A.map Prod.snd = signsOf X ∧ B.map Prod.snd = signsOf Y

namespace ReadsMap

variable {X Y Z U : RibbonCat} {A B C D : List (κ × Bool)}

/-- Readings in succession. -/
theorem comp {φ : X ⟶ Y} {ψ : Y ⟶ Z} (hφ : ReadsMap φ A B) (hψ : ReadsMap ψ B C) :
    ReadsMap (φ ≫ ψ) A C := by
  obtain ⟨W, n, Λ, h, rfl, hR, hA, -⟩ := hφ
  obtain ⟨W', n', Λ', h', rfl, hR', -, hC⟩ := hψ
  exact ⟨_, _, _, h.append h', ofWord_append h h', hR.append hR', hA, hC⟩

/-- An equality of objects is read. -/
theorem eqToHom (e : X = Y) (hA : A.map Prod.snd = signsOf X) :
    ReadsMap (CategoryTheory.eqToHom e) A A := by
  subst e
  exact ⟨[], [], 0, rfl, ofWord_nil _, Reads.nil A, hA, hA⟩

/-- A reading with passive ends on the left. -/
theorem whiskerLeft {φ : X ⟶ Y} (h : ReadsMap φ A B) {L : List (κ × Bool)}
    (hL : L.map Prod.snd = signsOf U) : ReadsMap (U ◁ φ) (L ++ A) (L ++ B) := by
  obtain ⟨W, n, Λ, h, rfl, hR, hA, hB⟩ := h
  obtain rfl : U = ofList (L.map Prod.snd) := hL.symm
  exact ⟨_, _, _, h.addLeft _, ofWord_map_addLeft _ h _, hR.addLeft L,
    by rw [List.map_append, hA]; rfl, by rw [List.map_append, hB]; rfl⟩

/-- A reading with passive ends on the right. -/
theorem whiskerRight {φ : X ⟶ Y} (h : ReadsMap φ A B) {R : List (κ × Bool)}
    (hR : R.map Prod.snd = signsOf U) : ReadsMap (φ ▷ U) (A ++ R) (B ++ R) := by
  obtain ⟨W, n, Λ, h, rfl, hW, hA, hB⟩ := h
  obtain rfl : U = ofList (R.map Prod.snd) := hR.symm
  exact ⟨_, _, _, h.addRight _, ofWord_map_addRight _ h _, hW.addRight R,
    by rw [List.map_append, hA]; rfl, by rw [List.map_append, hB]; rfl⟩

/-- Readings side by side. -/
theorem tensorHom {φ : X ⟶ Y} {ψ : Z ⟶ U} (hφ : ReadsMap φ A B) (hψ : ReadsMap ψ C D) :
    ReadsMap (φ ⊗ₘ ψ) (A ++ C) (B ++ D) := by
  rw [MonoidalCategory.tensorHom_def]
  obtain ⟨W, n, Λ, h, e, hR, hA, hB⟩ := id hφ
  obtain ⟨W', n', Λ', h', e', hR', hC, hD⟩ := id hψ
  exact (hφ.whiskerRight hC).comp (hψ.whiskerLeft hB)

/-- **A morphism read from the pairs of the bottom arcs to those of the top arcs presents a
class.** -/
theorem exists_presentsHom {g f : ℕ} {φ : ofList (pairSigns f) ⟶ ofList (pairSigns g)}
    (h : ReadsMap φ (pairEnds ((List.finRange f).map (Sum.inr : Fin f → ArcIndex g f)))
      (pairEnds ((List.finRange g).map (Sum.inl : Fin g → ArcIndex g f)))) :
    ∃ x : CobordismClass g f, PresentsHom φ x := by
  obtain ⟨W, n, Λ, hW, e, ⟨-, hR⟩, -, -⟩ := h
  obtain ⟨acc, hacc, -⟩ := hR [] []
  obtain ⟨x, hx⟩ := exists_presentsWord_of_reading (g := g) (f := f) id Function.injective_id
    (W := W) hW (new := n) (acc := acc) (by
      simpa [readWord, map_fst_pairEnds, List.flatMap_map, List.map_flatMap] using hacc)
  exact ⟨x, W, hW, e, hx⟩

end ReadsMap

omit [DecidableEq κ] in
/-- The signs of pairs of ends. -/
theorem map_snd_pairEnds_eq {n : ℕ} {as : List κ} (ha : as.length = n) :
    (pairEnds as).map Prod.snd = signsOf (arcsObj (pt true) (pt false) n) :=
  (map_snd_pairEnds as).trans (ha ▸ (arcsObj_eq_ofList as.length).symm)

/-- **A braid of strands is read.** -/
theorem readsMap_braidMap {m : ℕ} {A : List (κ × Bool)} {L : List RibbonCat}
    (hL : L = (A.map Prod.snd).map pt) (hLm : L.length = m) (x : ↥(PureBraidGroup m)) :
    ReadsMap (braidMap L hLm x) A A := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨v, rfl⟩ : ∃ v, BraidGroup.mk m (FreeGroup.mk v) = x := by
    obtain ⟨q, rfl⟩ := BraidGroup.mk_surjective m x
    exact ⟨q.toWord, by rw [FreeGroup.mk_toWord]⟩
  rw [braidMap, bandsHom_mk]
  subst hL
  have hA : A.length = m := by simpa using hLm
  have hb : ∀ c ∈ positions v, c.1 + 1 < A.length := fun c hc => hA ▸ lt_of_mem_positions hc
  have hp : permuteBy (positions v) A = A := permuteBy_positions_of_mem hx hA
  have hps : permuteBy (positions v) (A.map Prod.snd) = A.map Prod.snd :=
    permuteBy_positions_of_mem hx (by simpa using hA)
  have h : IsPath (A.map Prod.snd) (crossingSlabs (positions v) (A.map Prod.snd))
      (A.map Prod.snd) := by
    have h := isPath_crossingSlabs (positions v) (M := A.map Prod.snd) (by simpa using hb)
    rwa [hps] at h
  have hR := reads_crossingSlabs (positions v) A hb
  rw [hp] at hR
  have hw := ofWord_crossingSlabs_eq_wordMap (by simpa using hb) hps h
  have hX : (A.map Prod.snd) = signsOf (prodList ((A.map Prod.snd).map pt)) :=
    (prodList_map_pt _).symm
  refine ⟨_, [], _, hX ▸ h, ?_, hR, hX, hX⟩
  rw [CylinderLie.ofWord_cast hX.symm hX.symm _ h, hw]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- A hook on an arc is read. -/
theorem readsMap_bandGadget (a b : κ) :
    ReadsMap (bandGadget (cup true) (cap' true) : pt true ⊗ pt false ⟶ pt true ⊗ pt false)
      [(b, true), (b, false)] [(a, true), (a, false)] := by
  have e : bandGadget (cup true) (cap' true) =
      hookPlatArcs (RibbonCat.cup true) (cap' true) (s := pt true) (s' := pt false) := by
    rw [← cups_hookArcs]
    simp only [hookPlatArcs, LinkedRings.hookArcs]
    monoidal
  have hc := Reads.cup [(b, true), (b, false)] [] a true
  have hx := reads_crossingSlabs (claspAt 1 2)
    [(b, true), (b, false), (a, true), (a, false)] (by simp [claspAt, undoCrossings])
  have hk := Reads.cap [] [(a, true), (a, false)] b false
  have hperm : permuteBy (claspAt 1 2) [(b, true), (b, false), (a, true), (a, false)] =
      [(b, true), (b, false), (a, true), (a, false)] := rfl
  rw [hperm] at hx
  simp only [List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append,
    Bool.not_true, Bool.not_false] at hc hx hk
  exact ⟨hookPlat, _, _, isPath_hookPlat, ofWord_hookPlat.trans e.symm, (hc.append hx).append hk,
    rfl, rfl⟩

/-- **A row of hooks is read.** -/
theorem readsMap_gadgets : ∀ {n : ℕ} (as bs : List κ), as.length = n → bs.length = n →
    ReadsMap (tensorMany (bandGadget (cup true) (cap' true) : pt true ⊗ pt false ⟶ _) n)
      (pairEnds bs) (pairEnds as)
  | 0, [], [], _, _ =>
    ⟨[], [], 0, rfl, ofWord_nil _, Reads.nil _, rfl, rfl⟩
  | n + 1, a :: as, b :: bs, ha, hb =>
    (readsMap_bandGadget a b).tensorHom
      (readsMap_gadgets as bs (by simpa using ha) (by simpa using hb))

/-- A cap after a power of the twist is read. -/
theorem readsMap_twistedCap (t : ℤ) (u : κ) :
    ReadsMap ((twistAut true ^ t).hom ▷ pt false ≫ cap' true) [(u, true), (u, false)] [] := by
  obtain ⟨K, ⟨h, hK, e⟩, hR⟩ := exists_crossedCap t true u
  refine ⟨K, [], _, hK, ?_, hR, rfl, rfl⟩
  refine e.symm.trans ?_
  have p₁ : IsPath [true, false] (twistSlabs t true [] [false]) [true, false] :=
    isPath_twistSlabs t true [] [false]
  have p₂ : IsPath [true, false] [(⟨[], .cap false, []⟩ : Slab RibbonCat.sig)] [] := ⟨rfl, rfl⟩
  refine (ofWord_append p₁ p₂).trans (congrArg₂ (· ≫ ·) ?_ ?_)
  · exact (ofWord_twistSlabs_right t true false p₁ (isPath_twistSlabs _ _ [] [])).trans
      (congrArg (· ▷ pt false) (ofWord_twistSlabs _ _ _))
  · refine (RibbonCat.ofWord_singleton [] (.cap false) [] p₂).trans ?_
    exact (id_whiskerLeft _).trans ((Category.id_comp _).trans
      (Category.comp_id _))

/-- **Caps side by side are read** when each is. -/
theorem readsMap_capsList : ∀ {n : ℕ} {caps : Fin n → (pt true ⊗ pt false ⟶ 𝟙_ RibbonCat)},
    (∀ (i : Fin n) (a : κ), ReadsMap (caps i) [(a, true), (a, false)] []) →
    ∀ bs : List κ, bs.length = n → ReadsMap (capsList caps) (pairEnds bs) []
  | 0, _, _, [], _ => ⟨[], [], 0, rfl, ofWord_nil _, Reads.nil _, rfl, rfl⟩
  | n + 1, caps, h, b :: bs, hb => by
    refine ((h 0 b).tensorHom (readsMap_capsList (fun i => h i.succ) bs (by simpa using hb))).comp
      (C := []) ?_
    simp only [leftUnitor_hom_eq]
    exact ⟨[], [], 0, rfl, ofWord_nil _, Reads.nil _, rfl, rfl⟩

end FiniteTypeFoundations

end
