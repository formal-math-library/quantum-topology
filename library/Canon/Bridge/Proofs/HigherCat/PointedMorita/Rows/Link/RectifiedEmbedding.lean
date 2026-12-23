import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.CoreProducts
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.HomotopyMonomorphism
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Bridge.Proofs.InfinityCat.Rectification.Functoriality
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SegalColimits

/-!
# Rectified maps which embed and preserve colimits

A map between symmetric monoidal infinity-categories keeping coCartesian edges which on the
underlying infinity-categories is a homotopy monomorphism on the cores of maps out of every
simplicial set considered and preserves colimits of a shape does both on every value of the
rectified diagrams: at `⟨1⟩` evaluation compares the two, and the Segal maps give the other
values.

## Main results

* `HigherCat.Bridge.isHomotopyPullback_diag_piMap`
* `InfinityCat.Rectification.isHomotopyPullback_diag_coreMap_straightenMap`
* `InfinityCat.Rectification.preservesColimitOf_straightenMap`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

/-- Being a homotopy monomorphism on the cores of maps out of `K` goes back along squares with
trivial fibrations. -/
theorem isHomotopyPullback_diag_coreMap_ihom_of_rlp_square {X X' U U' : SSet.{u}} [Quasicategory X]
    [Quasicategory X'] [Quasicategory U] [Quasicategory U'] {e : X ⟶ U} {e' : X' ⟶ U'}
    {g : X ⟶ X'} {G : U ⟶ U'} (he : (MorphismProperty.monomorphisms SSet.{u}).rlp e)
    (he' : (MorphismProperty.monomorphisms SSet.{u}).rlp e') (w : g ≫ e' = e ≫ G) (K : SSet.{u})
    (h : IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom K).map G))
      (SSet.coreMap ((ihom K).map G))) :
    IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom K).map g))
      (SSet.coreMap ((ihom K).map g)) :=
  (isHomotopyPullback_diag_iff_of_isWeakEquivalence
    ((isWeakEquivalence_iff _).1
      (SSet.isWeakEquivalence_coreMap (SSet.isCategoricalEquivalence_of_rlp he)))
    ((isWeakEquivalence_iff _).1
      (SSet.isWeakEquivalence_coreMap (SSet.isCategoricalEquivalence_of_rlp he')))
    (by rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, w])).2 h

/-- Preserving colimits goes back along squares with trivial fibrations. -/
theorem preservesColimitOf_of_rlp_square {K X X' U U' : SSet.{u}} [Quasicategory X]
    [Quasicategory X'] [Quasicategory U] [Quasicategory U'] {e : X ⟶ U} {e' : X' ⟶ U'}
    {g : X ⟶ X'} {G : U ⟶ U'} (he : (MorphismProperty.monomorphisms SSet.{u}).rlp e)
    (he' : (MorphismProperty.monomorphisms SSet.{u}).rlp e') (w : g ≫ e' = e ≫ G)
    (h : ∀ d : K ⟶ U, SSet.PreservesColimitOf G d) (d : K ⟶ X) :
    SSet.PreservesColimitOf g d := fun k z _ hc => by
  obtain ⟨H, hH, -⟩ := hc.exists_homotopy
  have hk₁ : ι₁ ≫ k = SSet.const z := (congrArg (ι₁ ≫ ·) hH.symm).trans H.h₁
  have hG := h _ _ _ rfl
    ((SSet.isColimitCylinder_comp_iff_of_rlp he (Homotopy.ofCylinder k rfl hk₁)).2 hc)
  refine (SSet.isColimitCylinder_comp_iff_of_rlp he'
    (Homotopy.ofCylinder (a := ι₀ ≫ k ≫ g) (k ≫ g) rfl
      (by rw [← Category.assoc, hk₁, SSet.const_comp]))).1 ?_
  show SSet.IsColimitCylinder ((k ≫ g) ≫ e') (e'.app _ (g.app _ z))
  have wz : e'.app (op ⦋0⦌) (g.app _ z) = G.app _ (e.app _ z) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) z
  rw [Category.assoc, w, wz, ← Category.assoc]
  exact hG

/-- A finite product of homotopy monomorphisms is one. -/
theorem isHomotopyPullback_diag_piMap {ι : Type} [Finite ι] {A B : ι → SSet.{u}}
    [∀ i, KanComplex (A i)] [∀ i, KanComplex (B i)] (f : ∀ i, A i ⟶ B i)
    (hf : ∀ i, IsHomotopyPullback (𝟙 (A i)) (𝟙 (A i)) (f i) (f i)) :
    IsHomotopyPullback (𝟙 (∏ᶜ A)) (𝟙 (∏ᶜ A)) (Limits.Pi.map f) (Limits.Pi.map f) := by
  have := kanComplex_pi A
  have := kanComplex_pi B
  refine .of_isWeakEquivalence_lift rfl ?_
  have := fun i => kanComplex_hoPullback (f i) (f i)
  have e : hoPullback.lift (f := Limits.Pi.map f) (g := Limits.Pi.map f)
      (a := 𝟙 (∏ᶜ A)) (b := 𝟙 (∏ᶜ A)) rfl = (Limits.Pi.map fun i => hoPullback.lift (hf i).w) ≫
        (hoPullbackPiIso f f).inv := by
    rw [Iso.eq_comp_inv]
    refine Pi.hom_ext _ _ fun i => ?_
    simp only [hoPullbackPiIso, hoPullbackPiHom, Category.assoc, Pi.lift_π, Limits.Pi.map_π]
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (by simp) (by simp)
  rw [e]
  exact (isWeakEquivalence_pi_map fun i => (hf i).isWeakEquivalence_lift).comp
    (isWeakEquivalence_of_isIso _)

end HigherCat.Bridge

namespace InfinityCat

/-- A categorical equivalence to a finite product gives weak equivalences to the products of the
cores of quasicategories of maps, read with the cores of quasicategories. -/
theorem isWeakEquivalence_piLift_sSetCoreMap_ihom {ι : Type} [Finite ι] {X : SSet.{u}}
    [Quasicategory X] {B : ι → SSet.{u}} [∀ i, Quasicategory (B i)] (f : ∀ i, X ⟶ B i)
    (h : IsCategoricalEquivalence_o (Pi.lift f)) (K : SSet.{u}) :
    HigherCat.IsWeakEquivalence (Pi.lift fun i => SSet.coreMap ((ihom K).map (f i))) := by
  let c : ∀ (Z : SSet.{u}) [Quasicategory Z], (core ((ihom K).obj Z) : SSet.{u}) ⟶
      (SSet.core ((ihom K).obj Z) : SSet.{u}) := fun Z _ => Subcomplex.homOfLE (core_eq_core _).le
  have hc : ∀ (Z : SSet.{u}) [Quasicategory Z], IsIso (c Z) := fun Z _ =>
    ⟨Subcomplex.homOfLE (core_eq_core _).ge, rfl, rfl⟩
  have := hc X
  have := fun i => hc (B i)
  have e : (Pi.lift fun i => SSet.coreMap ((ihom K).map (f i))) = inv (c X) ≫
      (Pi.lift fun i => coreMap ((ihom K).map (f i))) ≫ Limits.Pi.map fun i => c (B i) := by
    rw [IsIso.eq_inv_comp]
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.lift_π, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc]
    rfl
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((isWeakEquivalence_piLift_coreMap_ihom f h K).comp (HigherCat.isWeakEquivalence_of_isIso _))

end InfinityCat

namespace InfinityCat.Rectification

open HigherCat (IsHomotopyPullback)
open HigherCat.Bridge (isHomotopyPullback_diag_iff_of_isWeakEquivalence
  isHomotopyPullback_diag_piMap)

variable {V V' : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : V' ⟶ NFin.{u}}
  (hq : IsSymmetricMonoidal q) (hq' : IsSymmetricMonoidal q') (φ : V ⟶ V') (hw : φ ≫ q' = q)
  (hφ : ∀ e : V _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge q' (φ.app _ e))
  {G : (underlying q : SSet.{u}) ⟶ (underlying q' : SSet.{u})}
  (hG : G ≫ (underlying q').ι = (underlying q).ι ≫ φ)

include hG in
omit hw hφ in
/-- Evaluation at the identity is natural in maps keeping coCartesian edges. -/
theorem straightenMap_evalFibre (hw : φ ≫ q' = q)
    (hφ : ∀ e : V _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge q' (φ.app _ e)) :
    (straightenMap φ hw hφ).app (FinPtd.of.{u} 1) ≫ evalFibre q' (FinPtd.of.{u} 1) =
      evalFibre q (FinPtd.of.{u} 1) ≫ G :=
  (cancel_mono (underlying q').ι).1 <| (Category.assoc _ _ _).trans <|
    (Eq.trans (b := evalFibre q (FinPtd.of.{u} 1) ≫ (underlying q).ι ≫ φ) rfl
      (congrArg (evalFibre q (FinPtd.of.{u} 1) ≫ ·) hG.symm)).trans (Category.assoc _ _ _).symm

include hq hq' hG

/-- A map which is a homotopy monomorphism on the cores of the maps out of `K` into the underlying
infinity-categories is one on those into every value of the rectified diagrams. -/
theorem isHomotopyPullback_diag_coreMap_straightenMap (K : SSet.{u})
    (hmono : IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom K).map G))
      (SSet.coreMap ((ihom K).map G))) (i : FinPtd.{u}) :
    IsHomotopyPullback (𝟙 _) (𝟙 _)
      (SSet.coreMap ((ihom K).map ((straightenMap φ hw hφ).app i)))
      (SSet.coreMap ((ihom K).map ((straightenMap φ hw hφ).app i))) := by
  obtain ⟨m⟩ := i
  have hs := quasicategory_straightenObj hq.isCoCartesianFibration
  have hs' := quasicategory_straightenObj hq'.isCoCartesianFibration
  have := hq.1.1
  have := hq'.1.1
  have := quasicategory_fibre q (NFin.pt.{u} 1)
  have := quasicategory_fibre q' (NFin.pt.{u} 1)
  let g := (straightenMap φ hw hφ).app (FinPtd.of.{u} 1)
  have h₁ : IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom K).map g))
      (SSet.coreMap ((ihom K).map g)) :=
    @HigherCat.Bridge.isHomotopyPullback_diag_coreMap_ihom_of_rlp_square _ _ _ _ (hs _) (hs' _)
      ‹_› ‹_› _ _ g G (rlp_evalFibre hq.isCoCartesianFibration _)
      (rlp_evalFibre hq'.isCoCartesianFibration _) (straightenMap_evalFibre φ hG hw hφ) K hmono
  -- the value at `⟨m⟩`, compared with the power of that at `⟨1⟩` by the Segal maps
  let A : ∀ {W : SSet.{u}}, (W ⟶ NFin.{u}) → Fin m → SSet.{u} := fun r _ =>
    (SSet.core ((ihom K).obj (straightenObj r (FinPtd.of.{u} 1))) : SSet.{u})
  have hA : ∀ β, KanComplex (A q β) := fun _ =>
    have := hs (FinPtd.of.{u} 1); SSet.kanComplex_core_of_quasicategory _
  have hA' : ∀ β, KanComplex (A q' β) := fun _ =>
    have := hs' (FinPtd.of.{u} 1); SSet.kanComplex_core_of_quasicategory _
  have hsegal : ∀ {W : SSet.{u}} {r : W ⟶ NFin.{u}}, IsSymmetricMonoidal r →
      HigherCat.IsWeakEquivalence (Pi.lift fun β : Fin m => SSet.coreMap ((ihom K).map
        ((straighten r).map ((Canon.SegalGamma.proj m β).toFun :
          FinPtd.of.{u} m ⟶ FinPtd.of.{u} 1)))) := fun {W r} hr => by
    exact @isWeakEquivalence_piLift_sSetCoreMap_ihom _ _ _
      (quasicategory_straightenObj hr.isCoCartesianFibration _) _
      (fun _ => quasicategory_straightenObj hr.isCoCartesianFibration _) _
      (isCategoricalEquivalence_segal_gamma hr m) K
  refine (isHomotopyPullback_diag_iff_of_isWeakEquivalence
    (f' := Limits.Pi.map fun _ : Fin m => SSet.coreMap ((ihom K).map g))
    (hsegal hq) (hsegal hq') (Pi.hom_ext _ _ fun β => ?_)).2
    (@isHomotopyPullback_diag_piMap _ _ _ _ hA hA' _ fun _ => h₁)
  rw [Category.assoc, Pi.lift_π, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc]
  exact (SSet.coreMap_comp _ _).symm.trans ((congrArg SSet.coreMap
    (((ihom K).map_comp _ _).symm.trans ((congrArg (ihom K).map
      ((straightenMap φ hw hφ).naturality _).symm).trans ((ihom K).map_comp _ _)))).trans
        (SSet.coreMap_comp _ _))

/-- A map preserving all colimits of a shape between the underlying infinity-categories preserves
them between all values of the rectified diagrams. -/
theorem preservesColimitOf_straightenMap {K : SSet.{u}}
    (hpres : ∀ d : K ⟶ (underlying q : SSet.{u}), SSet.PreservesColimitOf G d) (i : FinPtd.{u})
    (d : K ⟶ straightenObj q i) :
    SSet.PreservesColimitOf ((straightenMap φ hw hφ).app i) d := by
  obtain ⟨m⟩ := i
  have := hq.1.1
  have := hq'.1.1
  let g := (straightenMap φ hw hφ).app (FinPtd.of.{u} 1)
  have h₁ : ∀ d, SSet.PreservesColimitOf g (d : K ⟶ straightenObj q (FinPtd.of.{u} 1)) :=
    @HigherCat.Bridge.preservesColimitOf_of_rlp_square _ _ _ _ _
      (quasicategory_straightenObj hq.isCoCartesianFibration _)
      (quasicategory_straightenObj hq'.isCoCartesianFibration _)
      (quasicategory_fibre q _) (quasicategory_fibre q' _) _ _ g G
      (rlp_evalFibre hq.isCoCartesianFibration _)
      (rlp_evalFibre hq'.isCoCartesianFibration _) (straightenMap_evalFibre φ hG hw hφ) hpres
  refine Canon.SymmetricMonoidalQuasicategory.preservesColimitOf_of_proj
    (symmetricMonoidal hq') (m := m) (g := (straightenMap φ hw hφ).app (FinPtd.of.{u} m))
    (d := d) fun β => ?_
  let π : straightenObj q (FinPtd.of.{u} m) ⟶ straightenObj q (FinPtd.of.{u} 1) :=
    (straighten q).map ((Canon.SegalGamma.proj m β).toFun : FinPtd.of.{u} m ⟶ FinPtd.of.{u} 1)
  have hπ : SSet.PreservesColimitOf π d :=
    Canon.SymmetricMonoidalQuasicategory.preservesColimitOf_proj (symmetricMonoidal hq) (m := m) d β
  have hw' : π ≫ g = (straightenMap φ hw hφ).app (FinPtd.of.{u} m) ≫ (straighten q').map
      ((Canon.SegalGamma.proj m β).toFun : FinPtd.of.{u} m ⟶ FinPtd.of.{u} 1) :=
    (straightenMap φ hw hφ).naturality _
  have h := hπ.comp (h₁ (d ≫ π))
  rw [hw'] at h
  exact h

end InfinityCat.Rectification
