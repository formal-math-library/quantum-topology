/-
A local picture beside a product, in the two parts of the library.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Cobordisms
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Relabellings
import Canon.ClarkMorrisonWalker.Insertion
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.LinearCobordism

/-!
# A local picture beside a product, in both forms

If a picture in the other form is a picture of this form with its ends relabelled, then so is the
picture beside a product.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.Matches`: two pictures agree up to relabelling;
* `ClarkMorrisonWalker.DisorientedSurface.Matches.insertPicture`.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

attribute [local instance] DisorientedSmoothing.circleFintype DisorientedSmoothing.sourceFintype
  DisorientedSmoothing.sinkFintype

open Sum
open Canon.BarNatan (ComponentData)
open Canon.ClarkMorrisonWalker (Relabelling)

variable {S T S' T' M : DisorientedSmoothing}

namespace DisorientedSurface

/-- The regions of a surface as a finite type. -/
local instance {X Y : DisorientedSmoothing} (h : DisorientedSurface X Y) : Fintype h.Region :=
  Fintype.ofFinite _

/-- The seams of a surface as a finite type. -/
local instance {X Y : DisorientedSmoothing} (h : DisorientedSurface X Y) : Fintype h.Seam :=
  Fintype.ofFinite _

variable {Y : DisorientedSurface S T} {Y' : DisorientedSurface S' T'}

/-- A region carried into a larger boundary. -/
theorem otherRegion_eq_map (ψ : BoundaryPiece S T Y.Seam → BoundaryPiece S' T' Y'.Seam)
    (j : EndMark S T → EndMark S' T') (hj : Function.Injective j)
    (hψ : ∀ m b, ψ (sidePiece Y.seamOf m b) = sidePiece Y'.seamOf (j m) b) (r : Y.Region)
    (r' : Y'.Region) (hpiece : ∀ q, Y'.regionOf q = r' ↔ ∃ p, Y.regionOf p = r ∧ ψ p = q)
    (hψi : Function.Injective ψ)
    (hsurj : ∀ m b, Y'.regionOf (sidePiece Y'.seamOf m b) = r' → ∃ m₀, j m₀ = m)
    (he : Y'.euler r' = Y.euler r) (hd : Y'.dots r' = Y.dots r) :
    Y'.otherRegion r' = (Y.otherRegion r).map ψ := by
  have hs : (Y'.markSides r').card = (Y.markSides r).card := by
    refine (Finset.card_bij (fun x _ => (j x.1, x.2)) ?_ ?_ ?_).symm
    · intro x hx
      simp only [markSides, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (hpiece _).2 ⟨_, hx, hψ _ _⟩
    · intro x _ y _ h
      exact Prod.ext (hj (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
    · intro x hx
      simp only [markSides, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨m, hm⟩ := hsurj _ _ hx
      obtain ⟨p, hp, hp'⟩ := (hpiece _).1 hx
      refine ⟨(m, x.2), ?_, Prod.ext hm rfl⟩
      rw [← hp]
      exact congrArg Y.regionOf (hψi ((hψ m x.2).trans ((congrArg
        (fun n => sidePiece Y'.seamOf n x.2) hm).trans hp'.symm)))
  refine ComponentData.ext ?_ ?_ hd
  · refine Finset.ext fun q => (Y'.mem_otherRegion).trans ((hpiece q).trans ?_)
    rw [Canon.BarNatan.ComponentData.map_boundary, Finset.mem_image]
    exact ⟨fun ⟨p, hp, e⟩ => ⟨p, Y.mem_otherRegion.2 hp, e⟩,
      fun ⟨p, hp, e⟩ => ⟨p, Y.mem_otherRegion.1 hp, e⟩⟩
  · show 4 * Y'.euler r' - (Y'.markSides r').card = 4 * Y.euler r - (Y.markSides r).card
    rw [he, hs]

end DisorientedSurface

/-- The empty smoothing in both forms. -/
def emptyRelabelling :
    Relabelling DisorientedSmoothing.empty.toOther
      Canon.ClarkMorrisonWalker.DisorientedSmoothing.empty where
  circle := ⟨fun c => PEmpty.elim c, Fin.elim0, fun c => PEmpty.elim c, fun c => c.elim0⟩
  mark := ⟨fun m => (Sum.elim PEmpty.elim PEmpty.elim m), Empty.elim,
    fun m => (Sum.elim PEmpty.elim PEmpty.elim m), fun m => m.elim⟩
  isSink_mark m := (Sum.elim PEmpty.elim PEmpty.elim m)
  interval_mark x := (Sum.elim PEmpty.elim PEmpty.elim x.1)

variable (T M) in
/-- A disjoint union in both forms. -/
def unionRelabelling :
    Relabelling (T.disjointUnion M).toOther
      (Canon.ClarkMorrisonWalker.DisorientedSmoothing.disjointUnion T.toOther M.toOther) where
  circle := Equiv.refl _
  mark := Equiv.sumSumSumComm _ _ _ _
  isSink_mark := by rintro ((m | m) | (m | m)) <;> rfl
  interval_mark := by rintro ⟨(m | m) | (m | m), b⟩ <;> rfl

theorem symm_unionRelabelling_inl {M' T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (τ : Relabelling T.toOther T') (κ : Relabelling M.toOther M') (m : T.Mark) :
    ((unionRelabelling T M).trans (τ.disjointUnion κ)).mark.symm (inl (τ.mark m)) =
      (Equiv.sumSumSumComm T.Source M.Source T.Sink M.Sink).symm (inl m) :=
  congrArg (Equiv.sumSumSumComm T.Source M.Source T.Sink M.Sink).symm
    (congrArg inl (τ.mark.symm_apply_apply m))

theorem symm_unionRelabelling_inr {M' T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    (τ : Relabelling T.toOther T') (κ : Relabelling M.toOther M') (m : M.Mark) :
    ((unionRelabelling T M).trans (τ.disjointUnion κ)).mark.symm (inr (κ.mark m)) =
      (Equiv.sumSumSumComm T.Source M.Source T.Sink M.Sink).symm (inr m) :=
  congrArg (Equiv.sumSumSumComm T.Source M.Source T.Sink M.Sink).symm
    (congrArg inr (κ.mark.symm_apply_apply m))

namespace DisorientedSurface

/-- The picture `P'` of the other form is `P` with its ends relabelled. -/
def Matches (P : DisorientedSurface M DisorientedSmoothing.empty)
    {M' : Canon.ClarkMorrisonWalker.DisorientedSmoothing} (κ : Relabelling M.toOther M')
    (P' : Canon.ClarkMorrisonWalker.DisorientedSurface M'
      Canon.ClarkMorrisonWalker.DisorientedSmoothing.empty) : Prop :=
  (P.toOther.relabel κ emptyRelabelling).IsHomeomorphic P'

/-- The regions of a surface as a finite type. -/
local instance {X Y : DisorientedSmoothing} (h : DisorientedSurface X Y) : Fintype h.Region :=
  Fintype.ofFinite _

/-- The seams of a surface as a finite type. -/
local instance {X Y : DisorientedSmoothing} (h : DisorientedSurface X Y) : Fintype h.Seam :=
  Fintype.ofFinite _

/-- The regions of a product in both forms. -/
theorem map_otherRegion_product (T : DisorientedSmoothing) :
    Finset.univ.val.map (DisorientedSurface.product T).otherRegion =
      (Canon.ClarkMorrisonWalker.DisorientedSurface.refl T.toOther).regions := by
  obtain ⟨e, he, hreg⟩ : (DisorientedSurface.product T).toOther.IsHomeomorphic
      (Canon.ClarkMorrisonWalker.DisorientedSurface.refl T.toOther) :=
    Quotient.exact ((toOtherCob_mk (DisorientedSurface.product T)).symm.trans (toOtherCob_id T))
  have he' : ∀ m, e m = m := fun m => he (inl m)
  rw [← hreg]
  conv_lhs => rw [← Multiset.map_id (Finset.univ.val.map
      (DisorientedSurface.product T).otherRegion)]
  refine Multiset.map_congr (Multiset.map_congr (by congr) fun _ _ => rfl) fun p _ => ?_
  refine ((Canon.BarNatan.ComponentData.map_id p).symm).trans
    (congrArg (fun k => ComponentData.map k p) (funext fun x => ?_))
  rcases x with x | x | ⟨x, b⟩
  · rfl
  · rfl
  · exact congrArg (fun z => inr (inr (z, b))) (he' x).symm

variable {M' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
  {P : DisorientedSurface M DisorientedSmoothing.empty} {κ : Relabelling M.toOther M'}
  {P' : Canon.ClarkMorrisonWalker.DisorientedSurface M'
    Canon.ClarkMorrisonWalker.DisorientedSmoothing.empty}

/-- A picture beside a product, in both forms. -/
theorem Matches.insertPicture (h : P.Matches κ P') (T : DisorientedSmoothing)
    {T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing} (τ : Relabelling T.toOther T') :
    ((DisorientedSurface.insertPicture T P).toOther.relabel
      ((unionRelabelling T M).trans (τ.disjointUnion κ)) τ).IsHomeomorphic
        (Canon.ClarkMorrisonWalker.insertPicture T' P') := by
  refine Canon.ClarkMorrisonWalker.DisorientedSurface.IsHomeomorphic.trans ?_
    (((Canon.ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_refl_relabel τ).sideBySide
      h).relabel (Relabelling.refl _) (Relabelling.sumEmpty T'))
  refine ⟨Equiv.refl _, ?_, ?_⟩
  · rintro ((m | m) | m)
    · obtain ⟨m, rfl⟩ := τ.mark.surjective m
      refine (congrArg (fun n => (DisorientedSurface.insertPicture T P).seamOf (inl n))
        (symm_unionRelabelling_inl τ κ m)).trans (Eq.trans ?_ (congrArg
          (fun n => (inl n : T.Mark ⊕ P.Seam)) (τ.mark.symm_apply_apply m).symm))
      rcases m with m | m <;> rfl
    · obtain ⟨m, rfl⟩ := κ.mark.surjective m
      refine (congrArg (fun n => (DisorientedSurface.insertPicture T P).seamOf (inl n))
        (symm_unionRelabelling_inr τ κ m)).trans (Eq.trans ?_ (congrArg
          (fun n => (inr (P.seamOf (inl n)) : T.Mark ⊕ P.Seam)) (κ.mark.symm_apply_apply m).symm))
      rcases m with m | m <;> rfl
    · obtain ⟨m, rfl⟩ := τ.mark.surjective m
      refine (congrArg (fun n => (DisorientedSurface.insertPicture T P).seamOf (inr n))
        (τ.mark.symm_apply_apply m)).trans (Eq.trans ?_ (congrArg
          (fun n => (inl n : T.Mark ⊕ P.Seam)) (τ.mark.symm_apply_apply m).symm))
      rcases m with m | m <;> rfl
  · set I := DisorientedSurface.insertPicture T P
    have hI₁ : ∀ r, I.otherRegion (inl r) =
        ComponentData.map (A' := BoundaryPiece (T.disjointUnion M) T I.Seam)
          (DisorientedSurface.fromProduct T P) ((DisorientedSurface.product T).otherRegion r) :=
      fun r => DisorientedSurface.otherRegion_eq_map (Y := DisorientedSurface.product T) (Y' := I)
        (DisorientedSurface.fromProduct T P) (Sum.map (Sum.map inl inl) id)
        ((inl_injective.sumMap inl_injective).sumMap Function.injective_id)
        (fun m b => by rcases m with (m | m) | (m | m) <;> rfl) r (inl r)
        (fun q => by
          constructor
          · intro hq
            rcases q with (c | c) | c | ⟨m | z, b⟩
            · exact ⟨inl c, inl.inj hq, rfl⟩
            · cases hq
            · exact ⟨inr (inl c), inl.inj hq, rfl⟩
            · exact ⟨inr (inr (m, b)), inl.inj hq, rfl⟩
            · cases hq
          · rintro ⟨p, rfl, rfl⟩
            rcases p with c | c | ⟨m, b⟩ <;> rfl)
        (DisorientedSurface.fromProduct_injective T P)
        (fun m b hm => by
          rcases m with ((m | m) | (m | m)) | m
          · exact ⟨inl (inl m), rfl⟩
          · cases hm
          · exact ⟨inl (inr m), rfl⟩
          · cases hm
          · exact ⟨inr m, rfl⟩) rfl rfl
    have hI₂ : ∀ r, I.otherRegion (inr r) =
        ComponentData.map (A' := BoundaryPiece (T.disjointUnion M) T I.Seam)
          (DisorientedSurface.fromPicture T P) (P.otherRegion r) :=
      fun r => DisorientedSurface.otherRegion_eq_map (Y := P) (Y' := I)
        (DisorientedSurface.fromPicture T P)
        (Sum.elim (inl ∘ Sum.map inr inr) fun m => (Sum.elim PEmpty.elim PEmpty.elim m))
        (by
          rintro ((m | m) | m) ((n | n) | n) h
          all_goals first | exact (Sum.elim PEmpty.elim PEmpty.elim m) |
            exact (Sum.elim PEmpty.elim PEmpty.elim n) | (cases h <;> rfl))
        (fun m b => by
          rcases m with (m | m) | m
          exacts [rfl, rfl, (Sum.elim PEmpty.elim PEmpty.elim m)]) r (inr r)
        (fun q => by
          constructor
          · intro hq
            rcases q with (c | c) | c | ⟨m | z, b⟩
            · cases hq
            · exact ⟨inl c, inr.inj hq, rfl⟩
            · cases hq
            · cases hq
            · exact ⟨inr (inr (z, b)), inr.inj hq, rfl⟩
          · rintro ⟨p, rfl, rfl⟩
            rcases p with c | c | ⟨m, b⟩
            exacts [rfl, c.elim, rfl])
        (DisorientedSurface.fromPicture_injective T P)
        (fun m b hm => by
          rcases m with ((m | m) | (m | m)) | m
          · cases hm
          · exact ⟨inl (inl m), rfl⟩
          · cases hm
          · exact ⟨inl (inr m), rfl⟩
          · cases hm) rfl rfl
    show (Multiset.map _ (Finset.univ.val.map I.otherRegion)).map _ =
      Multiset.map _ (Multiset.map _ (Multiset.map _
        (Canon.ClarkMorrisonWalker.DisorientedSurface.refl T.toOther).regions) +
          Multiset.map _ (Multiset.map _ (Finset.univ.val.map P.otherRegion)))
    have hsplit : Finset.univ.val.map I.otherRegion =
        (Finset.univ.val.map (DisorientedSurface.product T).otherRegion).map
          (ComponentData.map (A' := BoundaryPiece (T.disjointUnion M) T I.Seam)
            (DisorientedSurface.fromProduct T P)) +
        (Finset.univ.val.map P.otherRegion).map
          (ComponentData.map (A' := BoundaryPiece (T.disjointUnion M) T I.Seam)
            (DisorientedSurface.fromPicture T P)) := by
      have hu : (Finset.univ : Finset ((DisorientedSurface.product T).Region ⊕ P.Region)).val =
          (Finset.univ : Finset (DisorientedSurface.product T).Region).val.map inl +
            (Finset.univ : Finset P.Region).val.map inr := rfl
      refine (Multiset.map_congr ((congrArg (fun F : Fintype _ => (@Finset.univ _ F).val)
        (Subsingleton.elim _ _)).trans hu) fun _ _ => rfl).trans ?_
      refine (Multiset.map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
      · refine (Multiset.map_map _ _ _).trans (Eq.trans ?_ (Multiset.map_map _ _ _).symm)
        exact Multiset.map_congr rfl fun r _ => hI₁ r
      · refine (Multiset.map_map _ _ _).trans (Eq.trans ?_ (Multiset.map_map _ _ _).symm)
        exact Multiset.map_congr rfl fun r _ => hI₂ r
    rw [hsplit, map_otherRegion_product]
    refine ((congrArg (Multiset.map _) (Multiset.map_add _ _ _)).trans
        (Multiset.map_add _ _ _)).trans
      (Eq.trans ?_ (Multiset.map_add _ _ _).symm)
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Eq.trans ?_ ((Multiset.map_map _ _ _).trans (Multiset.map_map _ _ _)).symm
      refine ((Multiset.map_map _ _ _).trans (Multiset.map_map _ _ _)).trans
        (Multiset.map_congr rfl fun p _ => ?_)
      show ComponentData.map _ (ComponentData.map _ (ComponentData.map _ p)) =
        ComponentData.map _ (ComponentData.map _ (ComponentData.map _ p))
      refine (((congrArg (ComponentData.map _) (ComponentData.map_map _ _ p)).trans
        (ComponentData.map_map _ _ p))).trans (Eq.trans ?_ ((congrArg (ComponentData.map _)
          (ComponentData.map_map _ _ p)).trans (ComponentData.map_map _ _ p)).symm)
      refine congrArg (fun k => ComponentData.map k p) (funext fun x => ?_)
      rcases x with c | c | ⟨m, b⟩ <;> rfl
    · refine Eq.trans ?_ ((Multiset.map_map _ _ _).trans (Multiset.map_map _ _ _)).symm
      refine ((Multiset.map_map _ _ _).trans (Multiset.map_map _ _ _)).trans
        (Multiset.map_congr rfl fun p _ => ?_)
      show ComponentData.map _ (ComponentData.map _ (ComponentData.map _ p)) =
        ComponentData.map _ (ComponentData.map _ (ComponentData.map _ p))
      refine (((congrArg (ComponentData.map _) (ComponentData.map_map _ _ p)).trans
        (ComponentData.map_map _ _ p))).trans (Eq.trans ?_ ((congrArg (ComponentData.map _)
          (ComponentData.map_map _ _ p)).trans (ComponentData.map_map _ _ p)).symm)
      refine congrArg (fun k => ComponentData.map k p) (funext fun x => ?_)
      rcases x with c | c | ⟨m, b⟩
      exacts [rfl, c.elim, rfl]

end DisorientedSurface

end ClarkMorrisonWalker

end
