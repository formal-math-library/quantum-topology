/-
The Kirby colours of the inclusion of Rep G in Z(Vec_G), as retracts of the regular object.
-/
import Canon.Lemmas.Dichromatic.RegularHom
import Canon.Lemmas.Semisimple.SplitProj
import Canon.Lemmas.TensorCat.BraidedDrinfeldMorphism
import Canon.Lemmas.TensorCat.FDRepSphericalDim
import Canon.Lemmas.TensorCat.PivotalFunctorDim
import Canon.Lemmas.TensorCat.PivotalTwistModular
import Canon.Lemmas.TensorCat.PivotalTwistSpherical
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Canon.QuantumInvariant.Dichromatic
import Canon.QuantumInvariant.Dichromatic.DoubleTwist

/-!
# The Kirby colours of the double of a finite group

In `Z(Vec_G)` the dimension of an object is the number of its basis vectors, so the regular
object `G × G` is the direct sum of the simple objects `Y`, each `dim Y` times: it carries
`Ω_D`.  An inclusion of `Rep G` as the objects of degree `1` preserves dimensions, so the
functions on `G` are the image of a representation that is the sum of the simple
representations `X`, each `dim X` times: they carry `FΩ_C`.

## Main results

* `Dichromatic.ribbonScalarDim_doubleTwist`: dimensions in the double count basis vectors.
* `Dichromatic.isUnitDegreeInclusion_iff`: the inclusions of `Rep G` in the degree of the unit.
* `Dichromatic.IsUnitDegreeInclusion.card_centerι_obj`: they keep the dimensions.
* `Dichromatic.IsUnitDegreeInclusion.exists_decomposition_kirbyProj`.
-/

open CategoryTheory MonoidalCategory Limits
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TensorCat TensorCat.VecG TensorCat.DrinfeldCenter groupCohomology

namespace Dichromatic

section Dim

variable {k : Type} [Field k] {G : Type} [Group G]

/-- The dimension of an object of `Z(Vec_G)` is the number of its basis vectors. -/
theorem ribbonScalarDim_doubleTwist (Y : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) :
    ribbonScalarDim k (doubleTwist k G) Y = (Fintype.card (centerι Y) : k) := by
  rw [doubleTwist, ribbonScalarDim_pivotalTwist, DrinfeldCenter.scalarDim_eq_forget,
    VecG.scalarDim_eq]

/-- A central object receives no morphism from a simple object other than the unit exactly when
all its degrees are `1`. -/
theorem forall_hom_eq_zero_iff_centerDegreeOne
    (Z : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) :
    (∀ X, Simple X → IsEmpty (X ≅ 𝟙_ _) →
        ∀ f : X ⟶ (DrinfeldCenter.forget _).obj Z, f = 0) ↔
      centerDegreeOne k (1 : mulCocycles₃ G kˣ) Z := by
  classical
  constructor
  · intro h i
    by_contra hne
    have hu : IsEmpty (single k (1 : mulCocycles₃ G kˣ) (centerDeg Z i) ≅ 𝟙_ _) := ⟨fun e => by
      have h0 : e.hom = 0 := VecG.hom_ext fun a b => by
        rw [mat_eq_zero e.hom (show centerDeg Z i ≠ 1 from hne)]
        rfl
      exact id_nonzero (single k (1 : mulCocycles₃ G kˣ) (centerDeg Z i))
        (by rw [← e.hom_inv_id, h0, zero_comp])⟩
    have h1 := congrArg (fun t => mat t PUnit.unit i)
      (h _ (single_simple _) hu (incl ((DrinfeldCenter.forget _).obj Z) i))
    simp [mat_incl] at h1
  · intro h X hX hu f
    obtain ⟨g, hg⟩ := (simpleClassEquiv k (1 : mulCocycles₃ G kˣ)).surjective (SimpleClass.mk X)
    obtain ⟨e₁⟩ := nonempty_out_simpleClassEquiv_iso k (1 : mulCocycles₃ G kˣ) g
    obtain ⟨e₂⟩ := SimpleClass.nonempty_out_mk_iso X
    let e : single k (1 : mulCocycles₃ G kˣ) g ≅ X := e₁.symm ≪≫ eqToIso (by rw [hg]) ≪≫ e₂
    have hg1 : g ≠ 1 := fun hg => by
      subst hg
      exact hu.false e.symm
    rw [← cancel_epi e.hom, comp_zero]
    exact VecG.hom_ext fun a b => by
      rw [mat_eq_zero _ (show g ≠ centerDeg Z b from (h b).symm ▸ hg1)]
      rfl

variable {F : FDRep k G ⥤ DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))} [F.Monoidal]

/-- The image of an inclusion of `Rep G` is the class of the objects of degree `1`. -/
theorem IsUnitDegreeInclusion.essImage_iff (hF : IsUnitDegreeInclusion F)
    (Z : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) :
    F.essImage Z ↔ centerDegreeOne k (1 : mulCocycles₃ G kˣ) Z :=
  (hF.essImage_iff_supported Z).trans (forall_hom_eq_zero_iff_centerDegreeOne Z)

/-- **An inclusion of `Rep G` in the degree of the unit** is a full ribbon inclusion whose image is
the class of the objects of degree `1`. -/
theorem isUnitDegreeInclusion_iff : IsUnitDegreeInclusion F ↔
    IsRepInclusion (doubleTwist k G) F ∧ F.essImage = centerDegreeOne k (1 : mulCocycles₃ G kˣ) :=
  ⟨fun hF => ⟨hF.toIsRepInclusion, funext fun Z => propext (hF.essImage_iff Z)⟩, fun h =>
    ⟨h.1, fun Z => (iff_of_eq (congrFun h.2 Z)).trans
      (forall_hom_eq_zero_iff_centerDegreeOne Z).symm⟩⟩

/-- The images have degree `1`. -/
theorem IsUnitDegreeInclusion.centerDegreeOne_obj (hF : IsUnitDegreeInclusion F) (V : FDRep k G) :
    centerDegreeOne k (1 : mulCocycles₃ G kˣ) (F.obj V) :=
  (hF.essImage_iff _).1 (F.obj_mem_essImage V)

/-- An inclusion of `Rep G` is pivotal for the pivotal structures of the trivial twist and of the
twist of the double, as it carries the one twist to the other. -/
theorem IsUnitDegreeInclusion.isPivotalFunctor (hF : IsUnitDegreeInclusion F)
    (hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))) :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    IsPivotalFunctor F := by
  let _ : F.Braided := { ‹F.Monoidal› with braided := hF.map_braiding }
  have hθ : IsTwist (doubleTwist k G) := isTwist_pivotalTwist _
  have h := isPivotalFunctor_twistPivotal F (θ := Iso.refl _) hC hθ fun X =>
    (F.map_id X).trans (hF.twist_obj X).symm
  rwa [show twistPivotal (doubleTwist k G) hθ = _ from twistPivotal_pivotalTwist] at h

variable [CharZero k]

/-- An inclusion of `Rep G` keeps the dimensions. -/
theorem IsUnitDegreeInclusion.card_centerι_obj (hF : IsUnitDegreeInclusion F) (V : FDRep k G) :
    Fintype.card (centerι (F.obj V)) = Module.finrank k V := by
  have hC : IsTwist (Iso.refl (𝟭 (FDRep k G))) := isTwist_refl_of_symmetric
  have := hF.additive
  have := hF.linear
  have hpiv := hF.isPivotalFunctor hC
  let _ : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
  have hne : 𝟙 (𝟙_ (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))) ≠ 0 := fun h =>
    id_unit_ne_zero (1 : mulCocycles₃ G kˣ) (congrArg (DrinfeldCenter.forget _).map h)
  have h := hpiv.scalarDim_obj k (fdRep_unit_end_bijective k G) hne V
  rw [DrinfeldCenter.scalarDim_eq_forget, VecG.scalarDim_eq,
    fdRep_scalarDim_twistPivotal_refl] at h
  exact_mod_cast h

end Dim

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : Type} [Group G] [Fintype G]
  [DecidableEq G] {F : FDRep k G ⥤ DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))}
  [F.Monoidal]

/-- The regular object, cut down or whole, is the sum of the colours with their weights as
multiplicities. -/
theorem IsUnitDegreeInclusion.exists_decomposition_kirbyProj (hF : IsUnitDegreeInclusion F)
    {hC : IsTwist (Iso.refl (𝟭 (FDRep k G)))} (whole : Bool) :
    letI : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
    ∃ (N : ℕ) (κ : Fin N → SimpleClass (DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) ⊕
        SimpleClass (FDRep k G))
      (ι : ∀ i, colour F (κ i) ⟶ kirbyObj k G) (π : ∀ i, kirbyObj k G ⟶ colour F (κ i)),
      (∀ i, ι i ≫ π i = 𝟙 _) ∧ (∀ i j, i ≠ j → ι i ≫ π j = 0) ∧
        ∑ i, π i ≫ ι i = kirbyProj k G whole ∧
        ∀ a, (Nat.card {i // κ i = a} : k) =
          if a.isLeft = whole then weight k (doubleTwist k G) a else 0 := by
  classical
  let _ : PivotalCategoryB (FDRep k G) := twistPivotal (Iso.refl _) hC
  have hG : (Nat.card G : k) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  cases whole
  · have := hF.additive
    have := hF.linear
    have := hF.full
    have := hF.faithful
    obtain ⟨V, ⟨e⟩⟩ := (hF.essImage_iff (regObject k G)).2 fun _ => rfl
    have : NeZero (Nat.card G : k) := ⟨hG⟩
    have := fdRep_isFusion (k := k) (G := G)
    obtain ⟨P⟩ := nonempty_decomposition_out k V
    have hcomp : ∀ i j, (F.map (P.ι i) ≫ e.hom ≫ regObjectIncl) ≫
        regObjectProj ≫ e.inv ≫ F.map (P.π j) = F.map (P.ι i ≫ P.π j) := fun i j => by
      simp [reassoc_of% regObjectIncl_comp_proj]
    refine ⟨P.n, fun i => .inr (P.idx i), fun i => F.map (P.ι i) ≫ e.hom ≫ regObjectIncl,
      fun i => regObjectProj ≫ e.inv ≫ F.map (P.π i), fun i => ?_, fun i j hij => ?_, ?_, ?_⟩
    · exact (hcomp i i).trans ((congrArg F.map (P.ι_π i)).trans (F.map_id _))
    · exact (hcomp i j).trans ((congrArg F.map (P.ι_π_ne i j hij)).trans (F.map_zero _ _))
    · calc ∑ i, (regObjectProj ≫ e.inv ≫ F.map (P.π i)) ≫ F.map (P.ι i) ≫ e.hom ≫ regObjectIncl
          = regObjectProj ≫ e.inv ≫ F.map (∑ i, P.π i ≫ P.ι i) ≫ e.hom ≫ regObjectIncl := by
            simp [F.map_sum, Preadditive.comp_sum, Preadditive.sum_comp]
        _ = kirbyProj k G false := by
            rw [P.total]
            simp [regObjectProj_comp_incl]
    · rintro (a | b)
      · simp
      · have h1 : Nat.card {i // P.idx i = b} = Module.finrank k (V ⟶ b.out) := by
          rw [← (P.projEquiv SimpleClass.homOrthogonal_out
            (fun i f => exists_eq_smul_id_of_surjective_algebraMap
              (IsLocallyFinite.bijective_algebraMap_end k i.out).2 f)
            SimpleClass.id_out_ne_zero b).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]
        have h2 : Module.finrank k (V ⟶ b.out) = Module.finrank k b.out := by
          rw [← hF.card_centerι_obj b.out, ← finrank_hom_regObject (hF.centerDegreeOne_obj b.out)]
          exact ((LinearEquiv.ofBijective (F.mapLinearMap k)
            ⟨F.map_injective, F.map_surjective⟩).trans
            (Linear.homCongr k e (Iso.refl _))).finrank_eq
        simp only [Sum.inr.injEq, Sum.isLeft_inr, if_true, h1, h2, weight, Sum.elim_inr,
          fdRep_scalarDim_twistPivotal_refl]
  · have := (isModular_pivotalTwist_drinfeldCenter k (1 : mulCocycles₃ G kˣ) hG).1.1
    have := IsLocallyFinite.hasKernels (k := k)
      (C := DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ)))
    obtain ⟨P⟩ := nonempty_decomposition_out k (kirbyObj k G)
    refine ⟨P.n, fun i => .inl (P.idx i), P.ι, P.π, P.ι_π, P.ι_π_ne,
      P.total.trans (if_pos rfl).symm, ?_⟩
    rintro (a | b)
    · have h1 : Nat.card {i // P.idx i = a} = Module.finrank k (kirbyObj k G ⟶ a.out) := by
        rw [← (P.projEquiv SimpleClass.homOrthogonal_out
          (fun i f => exists_eq_smul_id_of_surjective_algebraMap
            (IsLocallyFinite.bijective_algebraMap_end k i.out).2 f)
          SimpleClass.id_out_ne_zero a).finrank_eq, Module.finrank_pi, Nat.card_eq_fintype_card]
      simp only [Sum.inl.injEq, Sum.isLeft_inl, if_true, h1, finrank_hom_kirbyObj, weight,
        Sum.elim_inl, ribbonScalarDim_doubleTwist]
    · simp

end Dichromatic
