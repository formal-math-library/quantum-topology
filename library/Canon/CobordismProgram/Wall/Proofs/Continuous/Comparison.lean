import Canon.CobordismProgram.Wall.Proofs.Continuous.Conditions

/-!
# The continuous model of framed bordisms with a domain wall

Tuples of framed bordisms with a domain wall restrict to topological simplices as continuous
framed families with the side condition of the wall, naturally in the labels, the intervals and
the parameters, and this restriction is a weak equivalence at every index.

## Main definitions

* `CobordismProgram.Wall.toWallSide n`: the restriction.

## Main results

* `CobordismProgram.Wall.isWeakEquivalence_toWallSide_app`
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherBord
open CobordismLow (Opens.fieldBord)
open CobordismGeneral.Assembly (framesIso)
open CobordismProgram.Excision (sideSub)

noncomputable section

namespace CobordismProgram.Wall

variable (n : ℕ)

/-- Framed bordisms with a domain wall as continuous families with frames as fields. -/
def toFrameBord : Functor.uncurry.obj (PBordFrWallGamma n (n + 1)) ⟶
    Opens.fieldBord (frameType (n + 1) (n + 1)) :=
  Functor.uncurry.map (PBordFrWallGamma.forget n (n + 1) ≫ framedComparison (n + 1)) ≫
    (framesIso (n + 1)).hom

/-- The members of the restriction of a tuple are those of the tuple over the simplex. -/
theorem framedMembers_toOfDim {n m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    (p : FramedTuple (n + 1) m k a.len) :
    framedMembers p.toOfDim = p.toFamily.member ∘ stdToExt := by
  show (FramedParamFamily.topologicalEquiv.symm _).member = _
  rw [FramedTuple.toOfDim, Equiv.symm_apply_apply, FramedParamFamily.member_pull]
  rfl

/-- The restriction has the side condition of the wall. -/
theorem mem_toFrameBord {d : HigherCat.SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : ((Functor.uncurry.obj (PBordFrWallGamma n (n + 1))).obj d).obj L) :
    (sideSub (wallSide n)).Mem (((toFrameBord n).app d).app L z) := by
  let z' : StableWallTuple n (n + 1) d.1 (fun i ↦ (d.2.unop i).len) L.unop.len := z
  refine (isAdmissible_wallSide_iff (FramedTuple.toOfDim (a := L.unop) z'.1)).2 fun s ↦ ?_
  rw [framedMembers_toOfDim]
  exact ((forall_isWall_iff z'.1).1 z'.2 (stdToExt s)).1

/-- **Framed bordisms with a domain wall** as continuous framed families with the side condition
of the wall. -/
def toWallSide :
    Functor.uncurry.obj (PBordFrWallGamma n (n + 1)) ⟶ (sideSub (wallSide n)).toDiagram :=
  CobordismLow.Local.Sub.lift (toFrameBord n) (sideSub (wallSide n)) (mem_toFrameBord n)

variable (m : HigherCat.SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ)

/-- The simplices with the side condition of the wall are the continuous families of the model. -/
def wallContHom : ((sideSub (wallSide n)).toDiagram.obj (m, K)) ⟶
    (wallModel n m fun i ↦ (K.unop i).len).cont where
  app L := ↾fun z ↦
    let τ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) m
      (fun i ↦ (K.unop i).len) L.unop := z.1
    let σ : StructuredFamily (framingStructure (n + 1)) m (fun i ↦ (K.unop i).len) L.unop :=
      ((framesIso (n + 1)).inv.app (m, K)).app L τ
    ⟨framedMembers σ, ⟨FramedParamFamily.topologicalEquiv.symm σ, rfl⟩,
      (isAdmissible_wallSide_iff σ).1 <| by
        have h : ((framesIso (n + 1)).hom.app (m, K)).app L σ = τ :=
          ConcreteCategory.congr_hom (NatTrans.congr_app
            ((framesIso (n + 1)).inv_hom_id_app (m, K)) L) τ
        have h' : Excision.IsAdmissible (wallSide n) τ := z.2
        rw [← h] at h'
        exact h'⟩
  naturality L M f := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| by
    have hnat : ∀ y, ((framesIso (n + 1)).inv.app (m, K)).app M
        (((Opens.fieldBord (frameType (n + 1) (n + 1))).obj (m, K)).map f y) =
        ((Functor.uncurry.obj (CobordismLow.continuousBord (n + 1))).obj (m, K)).map f
          (((framesIso (n + 1)).inv.app (m, K)).app L y) := fun y ↦
      NatTrans.naturality_apply ((framesIso (n + 1)).inv.app (m, K)) f y
    obtain ⟨G, hG⟩ := FramedParamFamily.topologicalEquiv.surjective
      (show StructuredFamily (framingStructure (n + 1)) m (fun i ↦ (K.unop i).len) L.unop from
        ((framesIso (n + 1)).inv.app (m, K)).app L z.1)
    show framedMembers (((framesIso (n + 1)).inv.app (m, K)).app M
      (((Opens.fieldBord (frameType (n + 1) (n + 1))).obj (m, K)).map f z.1)) =
        framedMembers (((framesIso (n + 1)).inv.app (m, K)).app L z.1) ∘
          TopologicalSimplex.map f.unop
    rw [hnat]
    refine Eq.trans (b := framedMembers ((FramedParamFamily.topologicalEquiv G).reindex some
      (fun _ ↦ OrderHom.id) f.unop)) (by rw [hG]; rfl) ?_
    rw [← FramedParamFamily.topologicalEquiv_pull]
    refine Eq.trans ?_ (congrArg (fun σ ↦ framedMembers σ ∘ TopologicalSimplex.map f.unop) hG)
    show (FramedParamFamily.topologicalEquiv.symm _).member =
      (FramedParamFamily.topologicalEquiv.symm _).member ∘ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, FramedParamFamily.member_pull]

/-- They are all of them. -/
theorem isIso_wallContHom : IsIso (wallContHom n m K) := by
  have : ∀ L, IsIso ((wallContHom n m K).app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun z z' h ↦ ?_, fun ⟨v, hv, hw⟩ ↦ ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · refine Subtype.ext ((isIso_iff_bijective _).1 (inferInstance :
      IsIso (((framesIso (n + 1)).inv.app (m, K)).app L)) |>.1 ?_)
    exact FramedParamFamily.topologicalEquiv.symm.injective
      (FramedParamFamily.member_injective (congrArg Subtype.val h))
  · obtain ⟨G, rfl⟩ := hv
    let σ : StructuredFamily (framingStructure (n + 1)) m (fun i ↦ (K.unop i).len) L.unop :=
      FramedParamFamily.topologicalEquiv G
    refine ⟨⟨((framesIso (n + 1)).hom.app (m, K)).app L σ,
      (isAdmissible_wallSide_iff σ).2 fun s ↦ hw s⟩, Subtype.ext ?_⟩
    show framedMembers (((framesIso (n + 1)).inv.app (m, K)).app L
      (((framesIso (n + 1)).hom.app (m, K)).app L σ)) = _
    rw [show ((framesIso (n + 1)).inv.app (m, K)).app L
      (((framesIso (n + 1)).hom.app (m, K)).app L σ) = σ from
      ConcreteCategory.congr_hom (NatTrans.congr_app
        ((framesIso (n + 1)).hom_inv_id_app (m, K)) L) σ]
    rfl

/-- **The restriction is a weak equivalence** at every index. -/
theorem isWeakEquivalence_toWallSide_app
    (d : HigherCat.SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((toWallSide n).app d) := by
  obtain ⟨m, K⟩ := d
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1 ?_
  let F := wallModel n m fun i ↦ (K.unop i).len
  let e : (Functor.uncurry.obj (PBordFrWallGamma n (n + 1))).obj (m, K) ⟶ F.smooth :=
    { app := fun L ↦ ↾fun z : StableWallTuple n (n + 1) m (fun i ↦ (K.unop i).len) L.unop.len ↦
        ⟨(FramedTuple.toFamily z.1).member,
          ⟨⟨_, rfl⟩, fun s ↦ ((forall_isWall_iff z.1).1 z.2 s).1⟩,
          ⟨StableStrTuple.forget z.1, rfl⟩, fun s ↦ ((forall_isWall_iff z.1).1 z.2 s).2⟩
      naturality := fun L M f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| by
        let p : FramedTuple (n + 1) m (fun i ↦ (K.unop i).len) L.unop.len :=
          (show StableWallTuple n (n + 1) m _ _ from z).1
        show (FramedTuple.toFamily (StableStrTuple.spatial f.unop.toOrderHom p)).member = _
        exact (congrArg FramedParamFamily.member
          (FramedTuple.toFamily_spatial p f.unop.toOrderHom)).trans
            (FramedParamFamily.member_pull _ _) }
  have : ∀ L, IsIso (e.app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun z z' h ↦ Subtype.ext (FramedTuple.toFamily_injective
        (FramedParamFamily.member_injective (congrArg Subtype.val h :))),
      fun ⟨v, ⟨⟨G, hG⟩, hvm⟩, ⟨T, hT⟩, hve⟩ ↦ by
        obtain ⟨p, hp⟩ := FramedTuple.exists_toFamily_eq G ⟨T, ParamFamily.member_injective
          (hT.trans (funext fun s ↦ (congrArg FramedMember.base (congrFun hG s)).symm))⟩
        have hpv : p.toFamily.member = v := (congrArg FramedParamFamily.member hp).trans hG
        exact ⟨⟨p, (forall_isWall_iff p).2 fun s ↦ by rw [hpv]; exact ⟨hvm s, hve s⟩⟩,
          Subtype.ext hpv⟩⟩
  have := NatIso.isIso_of_isIso_app e
  have := isIso_wallContHom n m K
  have h := (Canon.IsWeakEquivalence.of_isIso e).comp F.isWeakEquivalence_restrict
  rw [show e ≫ F.restrict = (toWallSide n).app (m, K) ≫ wallContHom n m K from
    SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (by
      let p : FramedTuple (n + 1) m (fun i ↦ (K.unop i).len) L.unop.len :=
        (show StableWallTuple n (n + 1) m _ _ from z).1
      show p.toFamily.member ∘ stdToExt = framedMembers (((framesIso (n + 1)).inv.app (m, K)).app L
        (((framesIso (n + 1)).hom.app (m, K)).app L (FramedTuple.toOfDim (a := L.unop) p)))
      rw [show ((framesIso (n + 1)).inv.app (m, K)).app L
        (((framesIso (n + 1)).hom.app (m, K)).app L (FramedTuple.toOfDim (a := L.unop) p)) =
          FramedTuple.toOfDim (a := L.unop) p from
        ConcreteCategory.congr_hom (NatTrans.congr_app
          ((framesIso (n + 1)).hom_inv_id_app (m, K)) L) _]
      exact (framedMembers_toOfDim _).symm)] at h
  exact (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)).1 h

end CobordismProgram.Wall
