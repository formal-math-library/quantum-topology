/-
Cofinal maps between parts of slices.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.FullParts
import Canon.Bridge.Proofs.FactorizationHomology.Finality.Fibrewise
import Canon.Bridge.Proofs.FactorizationHomology.Finality.Pullback
import Canon.Bridge.Proofs.InfinityCat.SiftedShapes
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalCofinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory

/-!
# Cofinal maps between parts of slices

A map of quasicategories that is an equivalence on maps out of some vertices, into them and into
`x`, and meets all classes of the chosen vertices downstairs, carries the part of the slice over
`x` cofinally to that over its image.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.8 and Theorem 4.1.3.1.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.partSliceMap`: the map between parts of slices.
* `FieldTheoryResults.DefectTriple.isCofinal_partSliceMap`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open SSet.overVertex (fullSlice forget mapTo mapTo_forget idVertex idPoint rightAnodyne_idPoint)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X Z : SSet.{u}} {P : X _⦋0⦌ → Prop} {Q : Z _⦋0⦌ → Prop}

/-- The part of a slice on a property is the preimage of the full part. -/
theorem fullSlice_eq_preimage_forget (x : X _⦋0⦌) :
    fullSlice x P = (X.fullSubcomplex_o P).preimage (forget x) :=
  Subfunctor.ext <| funext fun _ ↦ Set.ext fun σ ↦ forall_congr' fun _ ↦
    iff_of_eq (congrArg P (NatTrans.naturality_apply (forget x) _ σ))

/-- The part of a slice over its full part. -/
def partForget (x : X _⦋0⦌) : (fullSlice x P : SSet.{u}) ⟶ (X.fullSubcomplex_o P : SSet.{u}) :=
  Subcomplex.lift ((fullSlice x P).ι ≫ forget x) (by
    rintro m - ⟨σ, rfl⟩
    exact (fullSlice_eq_preimage_forget (P := P) x).le m σ.2)

/-- The part of a slice is right fibred over the full part. -/
theorem isRightFibration_partForget [Quasicategory X] (x : X _⦋0⦌) :
    IsRightFibration_o (partForget (P := P) x) := by
  have key : ∀ (A : (overVertex x).Subcomplex), A = (X.fullSubcomplex_o P).preimage (forget x) →
      ∀ h : Subcomplex.range (A.ι ≫ forget x) ≤ X.fullSubcomplex_o P,
        IsRightFibration_o (Subcomplex.lift (A.ι ≫ forget x) h) := by
    rintro _ rfl h
    exact (isRightFibration_overVertex_forget x).fromPreimage _
  exact key _ (fullSlice_eq_preimage_forget x) _

variable (f : X ⟶ Z) (hPQ : ∀ a, P a → Q (f.app _ a)) (x : X _⦋0⦌)

/-- The map between parts of slices given by a map. -/
def partSliceMap : (fullSlice x P : SSet.{u}) ⟶ (fullSlice (f.app _ x) Q : SSet.{u}) :=
  Subcomplex.lift ((fullSlice x P).ι ≫ mapTo f x) (by
    rintro m - ⟨σ, rfl⟩ i
    refine (congrArg Q ?_).mp (hPQ _ (σ.2 i))
    rw [← NatTrans.naturality_apply]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (mapTo_forget f x) _) _).symm)

/-- The map between parts of slices lies over that of the full parts. -/
theorem partSliceMap_partForget :
    partSliceMap f hPQ x ≫ partForget _ = partForget x ≫ fullPartMap f hPQ :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app (mapTo_forget f x) m) σ.1)

/-- The pullback of the part downstairs along the map of full parts. -/
abbrev pulledPart : ((fullSlice (f.app _ x) Q : SSet.{u}) ⊗
    (X.fullSubcomplex_o P : SSet.{u})).Subcomplex :=
  baseChange.complex (fullPartMap f hPQ) (partForget (P := Q) (f.app _ x))

/-- The part upstairs maps to the pullback. -/
def toPulledPart : (fullSlice x P : SSet.{u}) ⟶ (pulledPart f hPQ x : SSet.{u}) :=
  Subcomplex.lift (lift (partSliceMap f hPQ x) (partForget x)) (by
    rintro m - ⟨σ, rfl⟩
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (partSliceMap_partForget f hPQ x) m) σ)

variable {f x}

/-- Where the map is an equivalence on maps into `x`, the pullback has the same fibres. -/
theorem isWeakEquivalence_fibre_toPulledPart (a : (Δ[0] : SSet.{u}) ⟶ X.fullSubcomplex_o P)
    (hx : Canon.IsWeakEquivalence (fibreMap f (a ≫ (X.fullSubcomplex_o P).ι) x)) :
    Canon.IsWeakEquivalence
      ((vertexFibre ((pulledPart f hPQ x).ι ≫ snd _ _) a).fromPreimage
        (toPulledPart f hPQ x)) := by
  let b := a ≫ (X.fullSubcomplex_o P).ι
  let pt : ∀ m, (Δ[0] : SSet.{u}).obj m := fun m ↦
    stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from m.unop)
  let U := (vertexFibre ((pulledPart f hPQ x).ι ≫ snd _ _) a).preimage (toPulledPart f hPQ x)
  let L := vertexFibre ((pulledPart f hPQ x).ι ≫ snd _ _) a
  -- both fibres consist of the simplices of the spaces of maps
  let up : (vertexFibre (forget x) b : SSet.{u}) ⟶ (U : SSet.{u}) :=
    { app := fun m ↦ ↾fun z ↦ ⟨⟨z.1, (fullSlice_eq_preimage_forget (P := P) x).ge m (by
        obtain ⟨c, hc⟩ := z.2
        exact (congrArg (· ∈ (X.fullSubcomplex_o P).obj m) hc).mp (a.app m c).2)⟩, by
          obtain ⟨c, hc⟩ := z.2
          exact ⟨c, Subtype.ext hc⟩⟩
      naturality := fun _ _ _ ↦ rfl }
  let down : (vertexFibre (forget (f.app _ x)) (b ≫ f) : SSet.{u}) ⟶ (L : SSet.{u}) :=
    { app := fun m ↦ ↾fun z ↦ ⟨⟨(⟨z.1, (fullSlice_eq_preimage_forget (P := Q) _).ge m (by
        obtain ⟨c, hc⟩ := z.2
        exact (congrArg (· ∈ (Z.fullSubcomplex_o Q).obj m) hc).mp
          ((fullPartMap f hPQ).app m (a.app m c)).2)⟩, a.app m (pt m)), by
          obtain ⟨c, hc⟩ := z.2
          exact Subtype.ext (hc.symm.trans
            (congrArg (fun e ↦ (b ≫ f).app m e) (eq_of_stdSimplex_zero c (pt m))))⟩, ⟨pt m, rfl⟩⟩
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
        exact (congrArg (a.app m') (eq_of_stdSimplex_zero _ _)).trans
          (NatTrans.naturality_apply a g (pt m)) }
  have hup : IsIso up := by
    have : ∀ m, IsIso (up.app m) := fun m ↦ (isIso_iff_bijective _).2
      ⟨fun z z' h ↦ Subtype.ext (congrArg (fun w ↦ w.1.1) h :),
        fun w ↦ ⟨⟨w.1.1, by
          obtain ⟨c, hc⟩ := w.2
          exact ⟨c, congrArg Subtype.val hc⟩⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have hdown : IsIso down := by
    have : ∀ m, IsIso (down.app m) := fun m ↦ (isIso_iff_bijective _).2
      ⟨fun z z' h ↦ Subtype.ext (congrArg (fun w ↦ w.1.1.1.1) h :), fun w ↦ by
        obtain ⟨⟨⟨τ, v⟩, hv⟩, c, hc⟩ := w
        refine ⟨⟨τ.1, c, ?_⟩, Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
        · exact (congrArg (fun e ↦ ((fullPartMap f hPQ).app m e).1) hc).trans
            (congrArg Subtype.val hv).symm
        · exact (congrArg (a.app m) (eq_of_stdSimplex_zero _ c)).trans hc⟩
    exact NatIso.isIso_of_isIso_app _
  have w : up ≫ L.fromPreimage (toPulledPart f hPQ x) = fibreMap f b x ≫ down := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · exact Subtype.ext rfl
    refine Subtype.ext ?_
    obtain ⟨c, hc⟩ := z.2
    rw [eq_of_stdSimplex_zero c (pt m)] at hc
    exact hc.symm
  refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso up)).1 ?_
  exact (congrArg Canon.IsWeakEquivalence w).mpr (hx.comp (Canon.IsWeakEquivalence.of_isIso down))

/-- **Cofinal maps between parts of slices.**  A map which is an equivalence on maps out of the
chosen vertices into them and into `x`, and meets every class of those downstairs, is cofinal
between the parts of the slices. -/
theorem isCofinal_partSliceMap [Quasicategory X] [Quasicategory Z]
    (hf : ∀ (a : (Δ[0] : SSet.{u}) ⟶ X) (b : X _⦋0⦌), P (yonedaEquiv a) → P b →
      Canon.IsWeakEquivalence (fibreMap f a b))
    (hx : ∀ a : (Δ[0] : SSet.{u}) ⟶ X, P (yonedaEquiv a) →
      Canon.IsWeakEquivalence (fibreMap f a x))
    (hs : ∀ q, Q q → ∃ (a : X _⦋0⦌) (e : Edge q (f.app _ a)), P a ∧ IsEquivalenceEdge_o e) :
    IsCofinal (partSliceMap f hPQ x) := by
  have := quasicategory_fullSubcomplex (X := X) P
  have := quasicategory_fullSubcomplex (X := Z) Q
  have hp : IsRightFibration_o (partForget (P := Q) (f.app _ x)) := isRightFibration_partForget _
  have hpB : IsRightFibration_o ((pulledPart f hPQ x).ι ≫ snd _ _) :=
    hp.of_isPullback (baseChange.isPullback _ _).flip
  obtain ⟨W, i, q, t, hi, ht, hiq, htq⟩ := exists_finalFactorisation_over hp
    ((pulledPart f hPQ x).ι ≫ fst _ _) fun s ↦ isWeakEquivalence_baseChange_pullback
      (isHomEquivalence_fullPartMap f hPQ hf) (isEssentiallySurjective_fullPartMap f hPQ hs)
      hp rfl s
  let t₀ := toPulledPart f hPQ x
  have e₁ : t₀ ≫ (pulledPart f hPQ x).ι ≫ fst _ _ = partSliceMap f hPQ x :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ rfl
  have e₂ : t₀ ≫ (pulledPart f hPQ x).ι ≫ snd _ _ = partForget x :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ rfl
  obtain ⟨W', i', q', t', hi', ht', hiq', htq'⟩ := exists_finalFactorisation_over hpB
    t₀ (isWeakEquivalence_baseChange_fibrewise hpB t₀
      ((congrArg (fun φ ↦ IsRightFibration_o φ) e₂).mpr (isRightFibration_partForget x)) fun a ↦
        isWeakEquivalence_fibre_toPulledPart hPQ a
          (hx _ (prop_of_mem_fullSubcomplex (yonedaEquiv a).2)))
  rw [← e₁]
  exact (isCofinal_of_factorisation hi' ht' htq' hiq').comp
    (isCofinal_of_factorisation hi ht htq hiq)

end FieldTheoryResults.DefectTriple
