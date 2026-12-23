import Canon.LanglandsStatement.SatakeFunctor.ChainPoint.Witnesses.Convolution
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.PartRestriction

/-!
# The convolution map

Bundles with a chain of modifications go to the first and the last with the composite of the
modifications.  At a tuple of points that are disjoint for different steps this is an equivalence.

## Main definitions and results

* `LanglandsStatement.ChainPoint.Modifications.compose`: the convolution map.
* `LanglandsStatement.ChainPoint.composite_toModifications`: the composite of the modifications of a
  chain is the identification of its bundles off all points.
* `LanglandsStatement.ChainPoint.toModificationsCompose`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor ClassicalLanglands InfinityCat
open LanglandsStatement.FactorisationOperation

namespace LanglandsStatement.ChainPoint

namespace Modifications

variable {B : Scheme.{u}} {Y V : Over B} {m : ℕ} {U : Fin m → Over B} {o : ∀ i, U i ⟶ Y}
  {v : V ⟶ Y} {h : ∀ i, V ⟶ U i} (e : ∀ i, h i ≫ o i = v) {G : Over B} [GrpObj G]

/-- The composite of the first modifications, on a part where all are given. -/
def composite (E : Modifications o G) (j : Fin (m + 1)) :
    (E.bundle 0).pullback v ≅ (E.bundle j).pullback v :=
  Fin.induction (motive := fun j => (E.bundle 0).pullback v ≅ (E.bundle j).pullback v)
    (Iso.refl _) (fun i α => α ≪≫ restrictPart (e i) (E.modification i)) j

theorem composite_succ (E : Modifications o G) (i : Fin m) :
    E.composite e i.succ = E.composite e i.castSucc ≪≫ restrictPart (e i) (E.modification i) :=
  Fin.induction_succ _ _ _

/-- Morphisms commute with the composites. -/
theorem composite_comm {E E' : Modifications o G} (f : E ⟶ E') (j : Fin (m + 1)) :
    E.composite e j ≪≫ pullbackMapIso v (f.1 j) =
      pullbackMapIso v (f.1 0) ≪≫ E'.composite e j := by
  induction j using Fin.induction with
  | zero => exact (Iso.refl_trans _).trans (Iso.trans_refl _).symm
  | succ i ih =>
    rw [composite_succ, composite_succ, Iso.trans_assoc, restrictPart_comm (e i) _ _ _ _ (f.2 i),
      ← Iso.trans_assoc, ih, Iso.trans_assoc]

/-- **The convolution map**: bundles with a chain of modifications go to the first bundle, the last
and the composite of all modifications. -/
def compose : Modifications o G ⥤ Modifications (fun _ : Fin 1 => v) G where
  obj E :=
    { bundle := fun | 0 => E.bundle 0 | 1 => E.bundle (Fin.last m)
      modification := fun | 0 => E.composite e (Fin.last m) }
  map f := ⟨fun | 0 => f.1 0 | 1 => f.1 (Fin.last m), fun | 0 => composite_comm e f _⟩
  map_id _ := Subtype.ext (funext fun | 0 => rfl | 1 => rfl)
  map_comp _ _ := Subtype.ext (funext fun | 0 => rfl | 1 => rfl)

end Modifications

variable {ρ : FactorisationOperation.{w}} {m : ℕ} {k : Type u} [CommRing k]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))}
  [GrpObj G] {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}

/-- The disc less the graphs of all points is a part of that less the graphs of some. -/
theorem offMap_offι (x : Label ρ → (testScheme R ⟶ X)) (S : Set (Label ρ)) :
    offMap x (Set.subset_univ S) ≫ offι x S = offι x Set.univ :=
  functionsTestHom_comp _ _ _ (Category.id_comp _)

namespace Steps

variable (s : Steps ρ m)

/-- The disc less the graphs of all points, before any step. -/
def off : ChainNode ρ where
  support := Set.univ
  punctured := Set.univ
  inputs := ∅
  isHecke := s.isHecke
  punctured_subset := subset_rfl
  inputs_subset := Set.empty_subset _
  mem_of_precedes _ _ _ h := h.elim

theorem stage_le_off (j : Fin (m + 1)) : s.stage j ≤ s.off :=
  s.stage_le_iff.2 fun _ _ _ _ _ => trivial

theorem mid_le_off (i : Fin m) : s.mid i ≤ s.off :=
  s.zigzag.mid_le (s.stage_le_off _) (s.stage_le_off _)

end Steps

variable {hx : IsClusterDisjoint X (colour ρ) x} {s : Steps ρ m}

/-- **The modifications of a chain compose** to the identification of its bundles off all points. -/
theorem composite_toModifications (A : ChainAt x hx G) (j : Fin (m + 1)) :
    ((toModifications s).obj A).composite (fun i => offMap_offι x (s.labels i)) j =
      (A.restrict (s.stage_le_off 0)).compare (A.restrict (s.stage_le_off j)) := by
  induction j using Fin.induction with
  | zero => exact (Iso.symm_self_id _).symm
  | succ i ih =>
    refine (Modifications.composite_succ _ _ _).trans ((congrArg (· ≪≫ _) ih).trans ?_)
    exact (congrArg (_ ≪≫ ·) (restrictPart_compare (offMap_offι x (s.labels i))
      (A.restrict (s.zigzag.before_le i)) (A.restrict (s.zigzag.after_le i))
      (A.restrict (s.mid_le_off i)) (A.restrict_trans _ _) (A.restrict_trans _ _)).symm).trans
        (MapOver.compare_trans _ _ _)

variable {m' : ℕ} {s' : Steps ρ m'} {j : Fin (m + 1)} {j' : Fin (m' + 1)}
  (h : s'.stage j' ≤ s.stage j)

/-- The bundles after the same inputs are the same. -/
def stageIso (A : ChainAt x hx G) :
    ((toModifications s).obj A).bundle j ≅ ((toModifications s').obj A).bundle j' :=
  MapOver.toIso (A.restrict h) (Sanity.functionsTestHom_eq_id (D := offData x ∅) _ rfl)

theorem stageIso_comm {A B : ChainAt x hx G} (f : A ⟶ B) :
    ((toModifications s).map f).1 j ≪≫ stageIso h B =
      stageIso h A ≪≫ ((toModifications s').map f).1 j' :=
  Iso.ext (Hom.ext (ChainAt.commutes_isoAt f h).inv)

variable (s)

/-- When no input precedes another the convolution map gives the one step of the chain. -/
def toModificationsCompose (hρ : ∀ a b, ¬ Precedes ρ a b) :
    toModifications (hx := hx) (G := G) s ⋙
        Modifications.compose (fun i => offMap_offι x (s.labels i)) ≅
      toModifications (oneStep s.isHecke hρ) := by
  let s' := oneStep s.isHecke hρ
  have h₀ : s'.stage 0 ≤ s.stage 0 := s'.stage_le_iff.2 fun a ha => absurd
    (iff_of_false (Fin.not_lt_zero _) fun h => Fin.not_lt_zero _ (s.mem_stage.1 h)) ha
  have h₁ : s'.stage 1 ≤ s.stage (Fin.last m) := s'.stage_le_iff.2 fun a ha => absurd
    (iff_of_true Nat.one_pos (s.mem_stage.2 (Fin.castSucc_lt_last _))) ha
  have h : s'.mid 0 ≤ s.off := s'.zigzag.mid_le (s'.stage_le_off _) (s'.stage_le_off _)
  refine NatIso.ofComponents (fun A => Modifications.isoMk
    (fun | 0 => stageIso h₀ A | 1 => stageIso h₁ A) fun | 0 => ?_) fun f => ?_
  · refine (congrArg (· ≪≫ _) (composite_toModifications A (Fin.last m))).trans
      ((MapOver.compare_comm_iff _ _ _ _ _ _).2 ⟨MapOver.toIso (Y := discOff x Set.univ)
        (A.restrict h) (Sanity.functionsTestHom_eq_id (D := offData x Set.univ) _ rfl), ?_, ?_⟩)
    · exact (A.restrict_trans _ _).trans (A.restrict_trans _ _).symm
    · exact (A.restrict_trans _ _).trans (A.restrict_trans _ _).symm
  · exact Subtype.ext (funext fun | 0 => stageIso_comm h₀ f | 1 => stageIso_comm h₁ f)

end LanglandsStatement.ChainPoint

end
