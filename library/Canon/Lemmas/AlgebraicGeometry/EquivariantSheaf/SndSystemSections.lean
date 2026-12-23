import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SndSystem
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CechSystemRestrict

/-!
# The sections of the pushforward systems

Over an open `V` of the second factor, the sums over the weights of the system of restrictions of
a module are its Čech system over `V`, compatibly with the restrictions to smaller opens.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.sndSectionsIso`: the comparison.
* `AlgebraicGeometry.GradedRingDiagram.sndToCech_totRes`: compatibility with restrictions.
-/

open CategoryTheory Limits TensorProduct DirectSum

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

/-- Restriction, componentwise. -/
theorem totRes_apply {P : Type} [Preorder P] {X : GradedRingDiagram P} (M : X.Modules) {U V : P}
    (h : U ≤ V) (z : Tot M U) (d : ℤ) :
    totRes M h z d = M.obj.map (homComponent h d d 1) (z d) := by
  induction z using DirectSum.induction_on with
  | zero =>
    rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | add y z hy hz => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hy, hz, map_add]
  | of e x =>
    show (DirectSum.toModule ℂ ℤ (Tot M V) _ (totOf M U e x)) d =
      M.obj.map (homComponent h d d 1) ((totOf M U e x) d)
    rw [DirectSum.toModule_lof]
    show (totOf M V e (M.obj.map (homComponent h e e 1) x)) d = _
    by_cases he : e = d
    · subst he
      rw [DirectSum.lof_apply, DirectSum.lof_apply]
    · rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm he),
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm he), map_zero]

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q} {ι : Type} (pos : Finset ι → P)
  (hpos : ∀ {S T : Finset ι}, S.Nonempty → S ⊆ T → pos S ≤ pos T) (V : Q)

/-- The comparison of the sections at a set, as a map of vector spaces. -/
def sndToCechLin (M : (X.prod Y).Modules) (S : Finset ι) :
    Tot (sndObj pos M S) V →ₗ[ℂ] (PLift S.Nonempty → Tot M (pos S, V)) :=
  DirectSum.toModule ℂ ℤ _ fun d => LinearMap.pi fun hS =>
    totOf M (pos S, V) d ∘ₗ LinearMap.proj hS

theorem sndToCechLin_totOf (M : (X.prod Y).Modules) (S : Finset ι) (d : ℤ)
    (x : (sndObj pos M S).obj.obj (⟨V, d⟩ : Y.Site)) (hS : PLift S.Nonempty) :
    sndToCechLin pos V M S (totOf (sndObj pos M S) V d x) hS =
      totOf M (pos S, V) d (sndAt x hS.down) := by
  rw [sndToCechLin, DirectSum.toModule_lof]
  rfl

theorem sndToCechLin_apply (M : (X.prod Y).Modules) (S : Finset ι) (y : Tot (sndObj pos M S) V)
    (hS : PLift S.Nonempty) (d : ℤ) :
    sndToCechLin pos V M S y hS d = sndAt (y d) hS.down := by
  induction y using DirectSum.induction_on with
  | zero => simp; rfl
  | add y z hy hz =>
    rw [map_add]
    show sndToCechLin pos V M S y hS d + sndToCechLin pos V M S z hS d = _
    rw [hy, hz]
    rfl
  | of e x =>
    show sndToCechLin pos V M S (totOf (sndObj pos M S) V e x) hS d =
      sndAt ((totOf (sndObj pos M S) V e x) d) hS.down
    rw [sndToCechLin_totOf]
    by_cases he : e = d
    · subst he
      rw [DirectSum.lof_apply, DirectSum.lof_apply]
    · rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm he),
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm he)]
      rfl

/-- The comparison of the sections at a set. -/
def sndToCech (M : (X.prod Y).Modules) (S : Finset ι) :
    (totFunctor V).obj (sndObj pos M S) ⟶ cechValue (X := X) pos V M S :=
  ModuleCat.ofHom (X := Tot (sndObj pos M S) V) (Y := cechValue (X := X) pos V M S)
    { toFun := sndToCechLin pos V M S
      map_add' := map_add _
      map_smul' := fun f y => valueAt_ext fun hS => by
        show sndToCechLin pos V M S (f • y) ⟨hS⟩ =
          sndRing X Y V (pos S) f • sndToCechLin pos V M S y ⟨hS⟩
        induction y using DirectSum.induction_on with
        | zero => simp
        | add y z hy hz =>
          rw [smul_add, map_add, map_add]
          show sndToCechLin pos V M S (f • y) ⟨hS⟩ + sndToCechLin pos V M S (f • z) ⟨hS⟩ =
            sndRing X Y V (pos S) f •
              (sndToCechLin pos V M S y ⟨hS⟩ + sndToCechLin pos V M S z ⟨hS⟩)
          rw [hy, hz, smul_add]
        | of d x =>
          induction f using piece_induction with
          | hadd a b ha hb =>
            rw [add_smul, map_add, map_add, add_smul, ← ha, ← hb]
            rfl
          | hpiece i a ha =>
            show sndToCechLin pos V M S (a • totOf (sndObj pos M S) V d x) ⟨hS⟩ =
              sndRing X Y V (pos S) a •
                sndToCechLin pos V M S (totOf (sndObj pos M S) V d x) ⟨hS⟩
            rw [smul_totOf rfl ha, sndToCechLin_totOf, sndToCechLin_totOf]
            refine Eq.trans ?_ (smul_totOf rfl (one_tmul_mem_piece (X := X) (U := pos S) ha)
              (sndAt x hS)).symm
            exact congrArg (totOf M (pos S, V) (d + i))
              (congrArg (fun k => M.obj.map k (sndAt x hS)) (Subtype.ext rfl)) }

theorem valueAt_sndToCech (M : (X.prod Y).Modules) (S : Finset ι) (y : Tot (sndObj pos M S) V)
    (hS : S.Nonempty) (d : ℤ) :
    valueAt (sndToCech pos V M S y) hS d = sndAt (y d) hS :=
  sndToCechLin_apply pos V M S y ⟨hS⟩ d

theorem sndToCech_bijective (M : (X.prod Y).Modules) (S : Finset ι) :
    Function.Bijective (sndToCech pos V M S).hom := by
  refine ⟨fun y z h => DirectSum.ext_component ℂ fun d => sndAt_ext fun hS => ?_, fun x => ?_⟩
  · exact ((valueAt_sndToCech pos V M S y hS d).symm.trans
      (congrArg (fun w => valueAt w hS d) h)).trans (valueAt_sndToCech pos V M S z hS d)
  · by_cases hS : S.Nonempty
    · obtain ⟨y, hy⟩ : ∃ y : Tot (sndObj pos M S) V,
          valueAt (sndToCech pos V M S y) hS = valueAt x hS := by
        induction valueAt x hS using DirectSum.induction_on with
        | zero => exact ⟨0, (congrArg (fun w => valueAt w hS) (map_zero _)).trans rfl⟩
        | add a b ha hb =>
          obtain ⟨y, rfl⟩ := ha
          obtain ⟨z, rfl⟩ := hb
          exact ⟨y + z, (congrArg (fun w => valueAt w hS) (map_add _ y z)).trans rfl⟩
        | of d a =>
          exact ⟨totOf (sndObj pos M S) V d (fun _ => a),
            sndToCechLin_totOf pos V M S d _ ⟨hS⟩⟩
      exact ⟨y, valueAt_ext fun _ => hy⟩
    · exact ⟨0, valueAt_ext fun h => absurd h hS⟩

/-- The restrictions of the functions of the second factor. -/
theorem homComponent_siteHom {U U' : P} (hU : U ≤ U') {V' : Q} (h : V ≤ V') (d : ℤ) :
    homComponent (X := X.prod Y) (show ((U, V) : P × Q) ≤ (U', V') from ⟨hU, h⟩) d d 1 =
      siteHom hU (homComponent (X := Y) h d d 1) :=
  Subtype.ext <| by
    have h1 {R : Type} [Preorder R] {Z : GradedRingDiagram R} (W : R) :
        (1 : Z.ring W) ∈ Z.piece W (d - d) := by
      rw [sub_self]; exact one_mem_piece W
    show _ = (1 : X.ring U') ⊗ₜ[ℂ] (homComponent (X := Y) h d d 1).1
    rw [homComponent_coe _ (h1 _), homComponent_coe _ (h1 _)]
    rfl

/-- Restriction to a smaller open of the second factor. -/
theorem sndToCech_totRes {V' : Q} (h : V ≤ V') (M : (X.prod Y).Modules) (S : Finset ι)
    (y : Tot (sndObj pos M S) V) (hS : S.Nonempty) :
    valueAt (sndToCech pos V' M S (totRes (sndObj pos M S) h y)) hS =
      totRes M (show ((pos S, V) : P × Q) ≤ (pos S, V') from ⟨le_rfl, h⟩)
        (valueAt (sndToCech pos V M S y) hS) := by
  refine DirectSum.ext_component ℂ fun d => ?_
  refine (valueAt_sndToCech pos V' M S _ hS d).trans ?_
  refine Eq.trans ?_ (totRes_apply M _ _ d).symm
  rw [homComponent_siteHom V le_rfl h, totRes_apply]
  exact congrArg (M.obj.map _) (valueAt_sndToCech pos V M S y hS d).symm

/-- **The sections of the system are the Čech system.** -/
def sndSectionsIso :
    sndSystem (X := X) (Y := Y) pos hpos ⋙ (Functor.whiskeringRight _ _ _).obj (totFunctor V) ≅
      cechSystem (X := X) (Y := Y) pos hpos V :=
  haveI hiso (M : (X.prod Y).Modules) (S : Finset ι) : IsIso (sndToCech pos V M S) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (sndToCech_bijective pos V M S)
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun S => @asIso _ _ _ _ _ (hiso M S))
    fun {S T} f => ModuleCat.hom_ext <| LinearMap.ext fun (y : Tot (sndObj pos M S) V) =>
      valueAt_ext fun hT => DirectSum.ext_component ℂ fun d => by
        show valueAt (sndToCech pos V M T
            (totMapLin V ((sndSystemObj pos hpos M).map f) y)) hT d =
          valueAt (cechTrans pos hpos V M (leOfHom f) (sndToCech pos V M S y)) hT d
        refine ((valueAt_sndToCech pos V M T _ hT d).trans (congrArg (fun z => sndAt z hT)
          (totMapLin_apply _ y d))).trans ?_
        show sndAt ((sndTrans pos hpos M (leOfHom f)).hom.app _ (y d)) hT = _
        by_cases hS : S.Nonempty
        · rw [cechTrans_apply pos hpos V M _ hS hT, sndTrans_apply pos hpos M _ hS hT,
            totRes_apply, homComponent_siteHom V (hpos hS (leOfHom f)) le_rfl,
            valueAt_sndToCech pos V M S y hS d]
          refine congrArg (fun k => M.obj.map k (sndAt (y d) hS)) (congrArg _ (Subtype.ext ?_))
          exact (homComponent_coe (X := Y) le_rfl
            (show (1 : Y.ring V) ∈ Y.piece V (d - d) by rw [sub_self]; exact one_mem_piece V)).symm
        · rw [cechTrans_apply_of_empty pos hpos V M _ hS hT,
            sndTrans_apply_of_empty pos hpos M _ hS hT]
          rfl)
    fun {M N} φ => NatTrans.ext <| funext fun S => ModuleCat.hom_ext <| LinearMap.ext fun
      (y : Tot (sndObj pos M S) V) => valueAt_ext fun hS => DirectSum.ext_component ℂ fun d => by
        show valueAt (sndToCech pos V N S (totMapLin V (sndMap pos φ S) y)) hS d =
          totMapLin (pos S, V) φ (valueAt (sndToCech pos V M S y) hS) d
        refine ((valueAt_sndToCech pos V N S _ hS d).trans (congrArg (fun z => sndAt z hS)
          (totMapLin_apply _ y d))).trans ?_
        refine Eq.trans ?_ ((totMapLin_apply φ _ d).trans
          (congrArg _ (valueAt_sndToCech pos V M S y hS d))).symm
        rfl

end AlgebraicGeometry.GradedRingDiagram
