/-
Composition with a free bimodule category fixes the vertices of the gadget quiver.
-/
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Bimodule
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Extension
import Canon.Lemmas.CategoryTheory.RepresentableSquare
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.FusionFieldTheory.Dualizable.FreeComposite
import Canon.Lemmas.FusionFieldTheory.Dualizable.TensorUnit
import Canon.Lemmas.TensorCat.SemisimpleHom
import Canon.Lemmas.TensorCat.SimpleUnit

/-!
# Rigidity of the gadget

Let the gadget be its own composite with a bimodule category `Z` that is free of rank one on
both sides. Composition with a generator is an autoequivalence of the gadget, and every
representation supported at one vertex goes to one supported at the same vertex: the vertices are
permuted because simple representations are supported at one vertex, and the further vertex and
then all nodes are fixed, by the numbers of arrows into the further vertex.

* `FieldTheoryResults.Spherical.Gadget.isSupported_image`: supports are kept.
* `FieldTheoryResults.Spherical.Gadget.isIso_image`: morphisms invertible at a vertex stay so.
* `FieldTheoryResults.Spherical.Gadget.isEquivalence_value`: the functor into the monoidal category given
  by a vertex is an equivalence.
-/

namespace FieldTheoryResults.Spherical.Gadget

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Dualizable
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxRightLinear Functor.OplaxRightLinear

universe w

noncomputable section

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [IsFusion k C.carrier]
  {n : ℕ} {G : C.carrier} {f : Fin n → (G ⊗ G ⟶ G)} {hG : Detects G}
  {Z : FinBimodCat k C C}

attribute [local instance] abelianCarrier Rep.rightAction

omit [IsFusion k C.carrier] in
/-- Tensoring on the left preserves finite colimits. -/
theorem preservesFiniteColimits_tensorLeft (x : C.carrier) :
    PreservesFiniteColimits (tensorLeft x) :=
  (C.tensor_bilinear.1 x).2.2

attribute [local instance] preservesFiniteColimits_tensorLeft

/-- The unit object placed at a vertex. -/
@[reducible]
def unitAt (p : Vert n) : Rep G f :=
  Rep.single p (𝟙_ C.carrier)

/-- The unit object placed at a vertex is a simple representation. -/
theorem simple_unitAt (p : Vert n) : Simple (unitAt (G := G) (f := f) p) := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  have hu := Rep.isSupported_single (G := G) (f := f) p (𝟙_ C.carrier)
  have : Simple ((unitAt (G := G) (f := f) p).obj p) :=
    Simple.of_iso (eqToIso (Rep.single_obj_self (G := G) (f := f) p _))
  refine ⟨fun {Y} φ hφ => ⟨fun hi h0 => ?_, fun h0 => ?_⟩⟩
  · have h := congrArg (fun t => Rep.Hom.app t p) h0
    have : IsIso (φ.app p) := ((Rep.ev p).mapIso (asIso φ)).isIso_hom
    exact id_nonzero ((unitAt (G := G) (f := f) p).obj p)
      (by rw [← IsIso.inv_hom_id (φ.app p)]; simp [h])
  · refine Rep.isIso_of_app _ fun q => ?_
    have := Rep.mono_app φ q
    by_cases hq : q = p
    · subst hq
      refine isIso_of_mono_of_nonzero fun h => h0 ?_
      exact hu.hom_ext_tgt h
    · exact isIso_of_source_target_iso_zero _ (IsZero.isoZero (IsZero.of_mono (φ.app q) (hu q hq)))
        (IsZero.isoZero (hu q hq))

/-- A representation supported at a vertex is the unit there, acted on by its object there. -/
def isoUnitAtAct {X : Rep G f} {p : Vert n} (hX : X.IsSupported p) :
    unitAt p ⊙ᵣ X.obj p ≅ X :=
  Rep.isoOfSupported (fun _ hq => (tensorRight (X.obj p)).map_isZero
      (Rep.isZero_single_obj (G := G) (f := f) hq (𝟙_ C.carrier)))
    hX (whiskerRightIso (eqToIso (Rep.single_obj_self (G := G) (f := f) p _)) _ ≪≫ λ_ _)

section Composite

variable (c : Composite (bimodule f hG) Z (bimodule f hG)) (m : Z.carrier)
  [(MonoidalRightAction.actionLeft C.carrier m).IsEquivalence]
  [(MonoidalLeftAction.actionRight C.carrier m).IsEquivalence]

/-- The product of a representation with an object of the bimodule category. -/
@[reducible]
def image (X : Rep G f) (z : Z.carrier) : Rep G f :=
  (c.functor.functor.obj X).obj z

/-- The product with a fixed representation commutes with the right actions. -/
@[reducible]
def imageRightLinear (X : Rep G f) : (c.functor.functor.obj X).RightLinear C.carrier :=
  c.rightLinear X

attribute [local instance] imageRightLinear

/-- The product with a fixed representation, evaluated at a vertex. -/
@[reducible]
def value (X : Rep G f) (p : Vert n) : Z.carrier ⥤ C.carrier :=
  c.functor.functor.obj X ⋙ Rep.ev p

omit [(MonoidalRightAction.actionLeft C.carrier m).IsEquivalence] in
/-- The product with a generator is an equivalence of the gadget. -/
theorem isEquivalence_image : (c.functor.functor.flip.obj m).IsEquivalence :=
  isEquivalence_flip_obj_of_free c.isRelativeDeligneProduct
    (bimodule f hG).isFiniteAbelian.abelian (bimodule f hG).rightAction_bilinear
    Z.leftAction_bilinear m

/-- Every object is the generator acted on from the right. -/
def generatorIso (z : Z.carrier) :
    m ⊙ᵣ (MonoidalRightAction.actionLeft C.carrier m).objPreimage z ≅ z :=
  (MonoidalRightAction.actionLeft C.carrier m).objObjPreimageIso z

/-- The product at an object is that at the generator, tensored. -/
def imageIso (X : Rep G f) (z : Z.carrier) :
    image c X z ≅ image c X m ⊙ᵣ (MonoidalRightAction.actionLeft C.carrier m).objPreimage z :=
  (c.functor.functor.obj X).mapIso (generatorIso m z).symm ≪≫
    (Functor.RightLinear.μᵣIso (C := C.carrier) (c.functor.functor.obj X) m _).symm

omit [(MonoidalLeftAction.actionRight C.carrier m).IsEquivalence] in
/-- The comparison with the product at the generator is natural in the representation. -/
theorem imageIso_naturality {X Y : Rep G f} (φ : X ⟶ Y) (z : Z.carrier) :
    (c.functor.functor.map φ).app z ≫ (imageIso c m Y z).hom =
      (imageIso c m X z).hom ≫ (c.functor.functor.map φ).app m ⊵ᵣ
        (MonoidalRightAction.actionLeft C.carrier m).objPreimage z := by
  have h := c.isBimoduleBalanced.2.1 φ m
    ((MonoidalRightAction.actionLeft C.carrier m).objPreimage z)
  change (c.functor.functor.map φ).app z ≫
      (c.functor.functor.obj Y).map (generatorIso m z).inv ≫ δᵣ (c.functor.functor.obj Y) m _ =
    ((c.functor.functor.obj X).map (generatorIso m z).inv ≫
        δᵣ (c.functor.functor.obj X) m _) ≫ (c.functor.functor.map φ).app m ⊵ᵣ _
  rw [← NatTrans.naturality_assoc, h, Category.assoc]

omit [(MonoidalLeftAction.actionRight C.carrier m).IsEquivalence] in
include m in
/-- Vanishing at a vertex is detected at the generator. -/
theorem isZero_image_of_generator {X : Rep G f} {p : Vert n}
    (h : IsZero ((image c X m).obj p)) (z : Z.carrier) : IsZero ((image c X z).obj p) :=
  ((tensorRight _).map_isZero h).of_iso ((Rep.ev p).mapIso (imageIso c m X z))

include m in
/-- The vertices are permuted. -/
theorem exists_perm : ∃ σ : Equiv.Perm (Vert n),
    ∀ p (z : Z.carrier), (image c (unitAt p) z).IsSupported (σ p) := by
  classical
  have := isEquivalence_image c m
  let θ : Rep G f ⥤ Rep G f := c.functor.functor.flip.obj m
  have : θ.Additive := (c.functor.isRightExactBilinear.2 m).1
  have hs : ∀ p, ∃ q, (image c (unitAt p) m).IsSupported q := fun p =>
    have := simple_unitAt (G := G) (f := f) p
    have : Simple (θ.obj (unitAt p)) := simple_obj θ _
    Rep.exists_supported_of_simple (X := θ.obj (unitAt p))
  choose s hs using hs
  have hs' : ∀ p z, (image c (unitAt p) z).IsSupported (s p) := fun p z q hq =>
    isZero_image_of_generator c m (hs p q hq) z
  have hsurj : Function.Surjective s := fun q => by
    have : Simple (θ.obj (θ.objPreimage (unitAt q))) :=
      have := simple_unitAt (G := G) (f := f) q
      Simple.of_iso (θ.objObjPreimageIso (unitAt q))
    have : Simple (θ.objPreimage (unitAt q)) := (simple_obj_iff θ _).1 inferInstance
    obtain ⟨p, hp⟩ := Rep.exists_supported_of_simple (X := θ.objPreimage (unitAt q))
    refine ⟨p, ?_⟩
    by_contra hne
    have hz : IsZero ((unitAt (G := G) (f := f) q).obj q) :=
      (hs' p _ q (Ne.symm hne)).of_iso ((Rep.ev q).mapIso
        ((θ.objObjPreimageIso (unitAt q)).symm ≪≫ θ.mapIso (isoUnitAtAct hp).symm ≪≫
          c.functor.balancing (unitAt p) ((θ.objPreimage (unitAt q)).obj p) m))
    exact (have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
      Simple.not_isZero (𝟙_ C.carrier) (hz.of_iso (eqToIso (Rep.single_obj_self (G := G) (f := f) q
          _)).symm))
  exact ⟨Equiv.ofBijective s ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩, hs'⟩

variable {c} {σ : Equiv.Perm (Vert n)}
  (hσ : ∀ p (z : Z.carrier), (image c (unitAt p) z).IsSupported (σ p))

include hσ in
omit [(MonoidalRightAction.actionLeft C.carrier m).IsEquivalence]
  [(MonoidalLeftAction.actionRight C.carrier m).IsEquivalence] in
/-- A representation supported at a vertex goes to one supported at the image of that vertex. -/
theorem isSupported_image_perm {X : Rep G f} {p : Vert n} (hX : X.IsSupported p)
    (z : Z.carrier) : (image c X z).IsSupported (σ p) := fun q hq =>
  (hσ p (X.obj p ⊙ₗ z) q hq).of_iso ((Rep.ev q).mapIso
    (((c.functor.functor.mapIso (isoUnitAtAct hX)).app z).symm ≪≫
      c.functor.balancing (unitAt p) (X.obj p) z))

include m hσ in
/-- A representation vanishing at a vertex goes to one vanishing at the image of that vertex. -/
theorem isZero_image_perm {X : Rep G f} {p : Vert n} (hX : IsZero (X.obj p)) (z : Z.carrier) :
    IsZero ((image c X z).obj (σ p)) := by
  refine isZero_image_of_generator c m ?_ z
  have := isEquivalence_image c m
  let θ : Rep G f ⥤ Rep G f := c.functor.functor.flip.obj m
  have : θ.Additive := (c.functor.isRightExactBilinear.2 m).1
  let F : Rep G f ⥤ C.carrier := θ ⋙ Rep.ev (σ p)
  change IsZero (F.obj X)
  have hlen : HasFiniteLength X := (isFiniteAbelian_rep f hG).hasFiniteLength X
  revert hX
  induction hlen with
  | zero X h => exact fun _ => F.map_isZero h
  | @step X' Y Q i q hw hi hq _ hQ ih =>
    intro hY
    have hX' : IsZero (X'.obj p) :=
      have := Rep.mono_app i p
      IsZero.of_mono (i.app p) hY
    have : Epi q := epi_of_isColimit_cofork hq.some
    have hQp : IsZero (Q.obj p) :=
      have := Rep.epi_app q p
      IsZero.of_epi (q.app p) hY
    obtain ⟨r, hr⟩ := Rep.exists_supported_of_simple (X := Q)
    have hQσ : IsZero (F.obj Q) := by
      rcases eq_or_ne r p with rfl | hne
      · refine F.map_isZero (Rep.isZero_of_obj fun s => ?_)
        by_cases hs : s = r
        · subst hs; exact hQp
        · exact hr s hs
      · exact isSupported_image_perm hσ hr m _ fun e => hne (σ.injective e).symm
    have hcolim := CokernelCofork.mapIsColimit _ (CokernelCofork.mapIsColimit _ hq.some θ)
      (Rep.ev (σ p))
    rw [IsZero.iff_id_eq_zero]
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hcolim (𝟙 (F.obj Y))
      ((ih hX').eq_of_src _ _)
    exact hl.symm.trans (by rw [hQσ.eq_of_src l 0]; exact comp_zero)

include m hσ in
/-- A morphism invertible at a vertex goes to morphisms invertible at the image of that
vertex. -/
theorem isIso_image_perm {X Y : Rep G f} (φ : X ⟶ Y) {p : Vert n} [IsIso (φ.app p)]
    (z : Z.carrier) : IsIso (((c.functor.functor.map φ).app z).app (σ p)) := by
  have := isEquivalence_image c m
  let θ : Rep G f ⥤ Rep G f := c.functor.functor.flip.obj m
  have : θ.Additive := (c.functor.isRightExactBilinear.2 m).1
  let F : Rep G f ⥤ C.carrier := θ ⋙ Rep.ev (σ p)
  have : Mono (F.map φ) := Preadditive.mono_of_cancel_zero _ fun g hg => by
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (KernelFork.mapIsLimit _
      (KernelFork.mapIsLimit _ (Rep.kernelForkIsLimit φ) θ) (Rep.ev (σ p))) g hg
    have hz : IsZero (F.obj (Rep.kernelRep φ)) :=
      isZero_image_perm m hσ (X := Rep.kernelRep φ) (isZero_kernel_of_mono (φ.app p)) m
    exact hl.symm.trans (by rw [hz.eq_of_tgt l 0]; exact zero_comp)
  have : Epi (F.map φ) := Preadditive.epi_of_cancel_zero _ fun g hg => by
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' (CokernelCofork.mapIsColimit _
      (CokernelCofork.mapIsColimit _ (Rep.cokernelCoforkIsColimit φ) θ) (Rep.ev (σ p))) g hg
    have hz : IsZero (F.obj (Rep.cokernelRep φ)) :=
      isZero_image_perm m hσ (X := Rep.cokernelRep φ) (isZero_cokernel_of_epi (φ.app p)) m
    exact hl.symm.trans (by rw [hz.eq_of_src l 0]; exact comp_zero)
  have hF : IsIso (F.map φ) := isIso_of_mono_of_epi _
  have h := congrArg (fun t => Rep.Hom.app t (σ p)) (imageIso_naturality c m φ z)
  have : IsIso (((c.functor.functor.map φ).app z).app (σ p) ≫
      (Rep.ev (σ p)).map (imageIso c m Y z).hom) := by
    refine (congrArg IsIso h).mpr ?_
    exact ((Rep.ev (σ p)).mapIso (imageIso c m X z) ≪≫
      (tensorRight _).mapIso (@asIso _ _ _ _ (F.map φ) hF)).isIso_hom
  have := ((Rep.ev (σ p)).mapIso (imageIso c m Y z)).isIso_hom
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ ((Rep.ev (σ p)).map (imageIso c m Y z).hom) this
    ‹_›

include m hσ in
/-- At a generator, the object of a unit at the image of its vertex is invertible. -/
theorem exists_inverse_image_unitAt (p : Vert n) :
    ∃ d, Nonempty ((image c (unitAt p) m).obj (σ p) ⊗ d ≅ 𝟙_ C.carrier) ∧
      Nonempty (d ⊗ (image c (unitAt p) m).obj (σ p) ≅ 𝟙_ C.carrier) := by
  have := isEquivalence_image c m
  let θ : Rep G f ⥤ Rep G f := c.functor.functor.flip.obj m
  have : θ.Additive := (c.functor.isRightExactBilinear.2 m).1
  let X := θ.objPreimage (unitAt (σ p))
  have hX : X.IsSupported p := by
    have : Simple X :=
      have := simple_unitAt (G := G) (f := f) (σ p)
      have : Simple (θ.obj X) := Simple.of_iso (θ.objObjPreimageIso _)
      (simple_obj_iff θ _).1 inferInstance
    obtain ⟨r, hr⟩ := Rep.exists_supported_of_simple (X := X)
    obtain rfl : r = p := by
      by_contra hne
      have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
      have hz : IsZero ((image c X m).obj (σ p)) :=
        isSupported_image_perm hσ hr m _ fun e => hne (σ.injective e).symm
      have e : (image c X m).obj (σ p) ≅ 𝟙_ C.carrier :=
        (Rep.ev (σ p)).mapIso (θ.objObjPreimageIso (unitAt (σ p))) ≪≫
          eqToIso (Rep.single_obj_self (G := G) (f := f) (σ p) (𝟙_ C.carrier))
      exact Simple.not_isZero (𝟙_ C.carrier) (hz.of_iso e.symm)
    exact hr
  let d := (MonoidalRightAction.actionLeft C.carrier m).objPreimage (X.obj p ⊙ₗ m)
  have i : (image c (unitAt p) m).obj (σ p) ⊗ d ≅ 𝟙_ C.carrier :=
    (Rep.ev (σ p)).mapIso ((imageIso c m (unitAt p) (X.obj p ⊙ₗ m)).symm ≪≫
      (c.functor.balancing (unitAt p) (X.obj p) m).symm ≪≫
      θ.mapIso (isoUnitAtAct hX) ≪≫ θ.objObjPreimageIso _) ≪≫
      eqToIso (Rep.single_obj_self (G := G) (f := f) (σ p) _)
  obtain ⟨S⟩ := exists_simpleBasis (k := k) (C := C.carrier)
  obtain ⟨j⟩ := S.nonempty_tensor_comm i
  exact ⟨d, ⟨i⟩, ⟨j⟩⟩

include m hσ in
/-- The further vertex is fixed. -/
theorem perm_top : σ .top = .top := by
  obtain ⟨p, hp⟩ := σ.surjective .top
  rcases p with u | _
  swap
  · exact hp
  exfalso
  have := isEquivalence_image c m
  let θ : Rep G f ⥤ Rep G f := c.functor.functor.flip.obj m
  have : HasFiniteBiproducts C.carrier := IsLocallyFinite.hasFiniteBiproducts k C.carrier
  let S : Rep G f := unitAt (.node u)
  have hS : S.IsSupported (.node u) := Rep.isSupported_single _ _
  let X : Rep G f := Rep.hat S
  have hX : ∀ r : Node n, r ≠ u → IsZero (X.obj (.node r)) := fun r hr =>
    hS (.node r) fun e => hr (by simpa using e)
  let q : X ⟶ S := Rep.toSupportedOfBefore hS (𝟙 (S.obj (.node u))) fun r hr => by
    rcases r with r | _
    · exact hX r fun e => (e ▸ hr).false
    · exact absurd hr (not_lt.2 (Vert.depth_le _))
  have hq : IsIso (q.app (.node u)) := by
    rw [show q.app (.node u) = 𝟙 (S.obj (.node u)) from Rep.toSupportedOfBefore_app ..]
    infer_instance
  have hsup : (θ.obj S).IsSupported .top := hp ▸ hσ (.node u) m
  have hq' : IsIso ((θ.map q).app .top) := hp ▸ isIso_image_perm m hσ q m
  let s : θ.obj S ⟶ θ.obj X := Rep.fromSupported hsup (inv ((θ.map q).app .top))
    fun r hr => absurd hr (not_lt.2 (Vert.depth_le r))
  have hs : θ.preimage s ≫ q = 𝟙 S := θ.map_injective (by
    rw [θ.map_comp, θ.map_preimage, θ.map_id]
    exact hsup.hom_ext_src (by simp [s]))
  let j : Fin u.weight := ⟨0, u.weight_pos⟩
  let b := fun e : (r : Node n) × Fin r.weight => S.obj (.node e.1)
  have h := (θ.preimage s).comm_mark u j
  have h' := congrArg (fun t => Rep.Hom.app t (.node u)) hs
  simp only [Rep.comp_app, Rep.id_app] at h'
  rw [show q.app (.node u) = 𝟙 (S.obj (.node u)) from Rep.toSupportedOfBefore_app ..] at h'
  have h'' : biproduct.ι b ⟨u, j⟩ = 0 := by
    have e : S.mark u j = 0 := rfl
    rw [e, zero_comp] at h
    have e' : (θ.preimage s).app (.node u) = 𝟙 (S.obj (.node u)) :=
      (Category.comp_id _).symm.trans h'
    rw [e'] at h
    exact (Category.id_comp _).symm.trans h
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  refine Simple.not_isZero (𝟙_ C.carrier)
    ((IsZero.iff_id_eq_zero _).2 ?_ |>.of_iso (eqToIso (Rep.single_obj_self (G := G) (f := f)
        (.node u) _)).symm)
  change 𝟙 (b ⟨u, j⟩) = 0
  rw [← biproduct.ι_π_self b ⟨u, j⟩, h'', zero_comp]

include m hσ in
/-- Every vertex is fixed. -/
theorem perm_eq (p : Vert n) : σ p = p := by
  classical
  have htop := perm_top m hσ
  have hnode : ∀ u : Node n, ∃ v, σ (.node u) = .node v := fun u => by
    rcases h : σ (.node u) with v | _
    · exact ⟨v, rfl⟩
    · simpa using σ.injective (h.trans htop.symm)
  choose τ hτ using hnode
  have := isEquivalence_image c m
  let θ : Rep G f ⥤ Rep G f := c.functor.functor.flip.obj m
  have : θ.Additive := (c.functor.isRightExactBilinear.2 m).1
  have : θ.Linear k := (c.functor.isRightExactBilinear.2 m).2.1
  have : HasFiniteBiproducts C.carrier := IsLocallyFinite.hasFiniteBiproducts k C.carrier
  have hfin := C.isFiniteAbelian.finite_hom
  have hle : ∀ u, u.weight ≤ (τ u).weight := fun u => by
    let S : Rep G f := unitAt (.node u)
    let T : Rep G f := unitAt .top
    have hS : S.IsSupported (.node u) := Rep.isSupported_single _ _
    have hT : T.IsSupported .top := Rep.isSupported_single _ _
    let X : Rep G f := Rep.hat S
    have hX : ∀ r : Node n, r ≠ u → IsZero (X.obj (.node r)) := fun r hr =>
      hS (.node r) fun e => hr (by simpa using e)
    let q : X ⟶ S := Rep.toSupportedOfBefore hS (𝟙 (S.obj (.node u))) fun r hr => by
      rcases r with r | _
      · exact hX r fun e => (e ▸ hr).false
      · exact absurd hr (not_lt.2 (Vert.depth_le _))
    have hq : IsIso (q.app (.node u)) := by
      rw [show q.app (.node u) = 𝟙 (S.obj (.node u)) from Rep.toSupportedOfBefore_app ..]
      infer_instance
    have hq' : IsIso ((θ.map q).app (.node (τ u))) := hτ u ▸ isIso_image_perm m hσ q m
    let K : Rep G f := Rep.single .top (X.obj .top)
    have hK : K.IsSupported .top := Rep.isSupported_single _ _
    let ι : K ⟶ X := Rep.fromSupported hK (eqToHom (Rep.single_obj_self (G := G) (f := f) .top _))
      fun r hr => absurd hr (not_lt.2 (Vert.depth_le r))
    have hι : IsIso (ι.app .top) := by
      rw [show ι.app .top = eqToHom (Rep.single_obj_self (G := G) (f := f) .top (X.obj .top)) from
        Rep.fromSupported_app ..]
      infer_instance
    have hι' : IsIso ((θ.map ι).app .top) := htop ▸ isIso_image_perm m hσ ι m
    have hθT : (θ.obj T).IsSupported .top := htop ▸ hσ .top m
    have hθS : (θ.obj S).IsSupported (.node (τ u)) := hτ u ▸ hσ (.node u) m
    let g := (θ.obj T).obj .top
    let a := (θ.obj X).obj (.node (τ u))
    let W := (θ.obj X).obj .top
    -- the arrows out of the image of `u` detect the morphisms out of the further vertex
    let R : (W ⟶ g) →ₗ[k] (Fin (τ u).weight → (a ⟶ g)) :=
      { toFun := fun h j => (θ.obj X).mark (τ u) j ≫ h
        map_add' := fun _ _ => funext fun _ => Preadditive.comp_add ..
        map_smul' := fun _ _ => funext fun _ => Linear.comp_smul .. }
    have hR : Function.Injective R := by
      rw [injective_iff_map_eq_zero]
      intro h hh
      have hz : ∀ r, r ≠ τ u → IsZero ((θ.obj X).obj (.node r)) := fun r hr => by
        obtain ⟨r₀, hr₀⟩ := σ.surjective (.node r)
        rcases r₀ with r₀ | _
        · have hne : r₀ ≠ u := fun e => hr (by
            subst e
            exact (Vert.node.inj (hr₀.symm.trans (hτ r₀))))
          exact hr₀ ▸ isZero_image_perm m hσ (hX r₀ hne) m
        · simp [htop] at hr₀
      let φ : θ.obj X ⟶ θ.obj T := Rep.toSupported hθT h
        (fun e => by rw [Rep.spot_of_ne _ (by simp), comp_zero])
        (fun e => by rw [Rep.spot_of_ne _ (by simp), comp_zero])
        (fun r j => by
          rw [Rep.spot_self]
          rcases eq_or_ne r (τ u) with rfl | hr
          · exact congrFun hh j
          · exact (hz r hr).eq_of_src _ _)
      have h0 : θ.preimage φ = 0 := Rep.hat_hom_ext fun r =>
        (hT (.node r) (by simp)).eq_of_tgt _ _
      have h1 : φ = 0 := by rw [← θ.map_preimage φ, h0, θ.map_zero]
      calc h = φ.app .top := (Rep.toSupported_app ..).symm
        _ = 0 := by rw [h1, Rep.zero_app]
    -- there are as many independent morphisms as arrows out of `u`
    let eT : S.obj (.node u) ⟶ T.obj .top :=
      eqToHom ((Rep.single_obj_self (G := G) (f := f) _ _).trans (Rep.single_obj_self (G := G)
          (f := f) _ _).symm)
    let b := fun e : (r : Node n) × Fin r.weight => S.obj (.node e.1)
    let B : (Fin u.weight → k) →ₗ[k] (X.obj .top ⟶ T.obj .top) :=
      { toFun := fun v => ∑ j, v j • (biproduct.π b ⟨u, j⟩ ≫ eT)
        map_add' := fun v v' => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r v => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    have hB : Function.Injective B := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      funext j
      have h : v j • (eT : b ⟨u, j⟩ ⟶ T.obj .top) = 0 := by
        have h := congrArg (fun t => biproduct.ι b ⟨u, j⟩ ≫ t) hv
        simp only [B, LinearMap.coe_mk, AddHom.coe_mk, Preadditive.comp_sum, Linear.comp_smul,
          comp_zero] at h
        rw [Finset.sum_eq_single j (fun i _ hij => by
          rw [biproduct.ι_π_ne_assoc _ (fun e => hij (by simpa using e.symm)), zero_comp,
            smul_zero]) (by simp)] at h
        simpa using h
      refine (smul_eq_zero.1 h).resolve_right fun h0 => ?_
      have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
      refine id_nonzero (𝟙_ C.carrier) ?_
      have := congrArg (fun t => eqToHom (Rep.single_obj_self (G := G) (f := f) (.node u)
        (𝟙_ C.carrier)).symm ≫ t ≫ eqToHom (Rep.single_obj_self (G := G) (f := f) .top _)) h0
      simpa [eT] using this
    let evK : (K ⟶ T) →ₗ[k] (K.obj .top ⟶ T.obj .top) := (Rep.ev .top).mapLinearMap k
    let evW : (θ.obj K ⟶ θ.obj T) →ₗ[k] ((θ.obj K).obj .top ⟶ g) := (Rep.ev .top).mapLinearMap k
    have hθK : (θ.obj K).IsSupported .top := htop ▸ isSupported_image_perm hσ hK m
    let e₁ := LinearEquiv.ofBijective evK (Rep.homEquivOfSupported hK hT).bijective
    let e₂ := LinearEquiv.ofBijective evW (Rep.homEquivOfSupported hθK hθT).bijective
    let e₃ := LinearEquiv.ofBijective (θ.mapLinearMap k : (K ⟶ T) →ₗ[k] _)
      ⟨θ.map_injective, fun ψ => ⟨θ.preimage ψ, θ.map_preimage ψ⟩⟩
    have hW : u.weight ≤ Module.finrank k (W ⟶ g) := by
      have := hfin (X.obj .top) (T.obj .top)
      have h1 := LinearMap.finrank_le_finrank_of_injective hB
      rw [Module.finrank_fin_fun] at h1
      refine h1.trans_eq ?_
      rw [(Linear.homCongr k (eqToIso (Rep.single_obj_self (G := G) (f := f) .top (X.obj
          .top))).symm
        (Iso.refl (T.obj .top))).finrank_eq, ← e₁.finrank_eq, e₃.finrank_eq, e₂.finrank_eq]
      exact (Linear.homCongr k (asIso ((θ.map ι).app .top)) (Iso.refl g)).finrank_eq
    have ha : Module.finrank k (a ⟶ g) ≤ 1 := by
      rw [(Linear.homCongr k (asIso ((θ.map q).app (.node (τ u)))) (Iso.refl g)).finrank_eq]
      have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
      have hinv : ∀ r v, σ r = v → Simple ((θ.obj (unitAt r)).obj v) := fun r v e => by
        subst e
        obtain ⟨d, ⟨i⟩, ⟨j⟩⟩ := exists_inverse_image_unitAt m hσ r
        exact simple_of_tensorIso_unit i j
      have := hinv _ _ (hτ u)
      have : Simple g := hinv _ _ htop
      let evS : (θ.obj S ⟶ θ.obj S) →ₗ[k] _ := (Rep.ev (.node (τ u))).mapLinearMap k
      let evS' : (S ⟶ S) →ₗ[k] _ := (Rep.ev (.node u)).mapLinearMap k
      let e₄ := LinearEquiv.ofBijective evS (Rep.homEquivOfSupported hθS hθS).bijective
      let e₅ := LinearEquiv.ofBijective evS' (Rep.homEquivOfSupported hS hS).bijective
      let e₆ := LinearEquiv.ofBijective (θ.mapLinearMap k : (S ⟶ S) →ₗ[k] _)
        ⟨θ.map_injective, fun ψ => ⟨θ.preimage ψ, θ.map_preimage ψ⟩⟩
      have h1 : Module.finrank k ((θ.obj S).obj (.node (τ u)) ⟶ (θ.obj S).obj (.node (τ u))) =
          1 := by
        refine e₄.finrank_eq.symm.trans (e₆.finrank_eq.symm.trans (e₅.finrank_eq.trans ?_))
        refine ((Linear.homCongr k (eqToIso (Rep.single_obj_self (G := G) (f := f) (.node u) (𝟙_
            C.carrier)))
            (eqToIso (Rep.single_obj_self (G := G) (f := f) (.node u) (𝟙_
                C.carrier)))).finrank_eq).trans ?_
        exact ((LinearEquiv.ofBijective (Algebra.linearMap k (End (𝟙_ C.carrier)))
          IsFusion.unit_end).finrank_eq).symm.trans (Module.finrank_self k)
      rw [TensorCat.finrank_hom_simple_of_finrank_end _ g h1]
      split_ifs <;> simp
    have := hfin a g
    refine hW.trans ((LinearMap.finrank_le_finrank_of_injective hR).trans ?_)
    rw [Module.finrank_pi_fintype]
    exact (Finset.sum_le_sum fun _ _ => ha).trans (by simp)
  have hinj : Function.Injective τ := fun u v e =>
    Vert.node.inj (σ.injective ((hτ u).trans (e ▸ (hτ v).symm)))
  have hsum : ∑ u, Node.weight u = ∑ u : Node n, (τ u).weight :=
    (Fintype.sum_equiv (Equiv.ofBijective τ ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩)
      _ _ fun _ => rfl).symm
  rcases p with u | _
  · rw [hτ u]
    exact congrArg Vert.node (Node.weight_injective
      ((Finset.sum_eq_sum_iff_of_le fun v _ => hle v).1 hsum u (Finset.mem_univ u)).symm)
  · exact htop

variable (c)

include m in
/-- A representation supported at a vertex goes to one supported at that vertex. -/
theorem isSupported_image {X : Rep G f} {p : Vert n} (hX : X.IsSupported p) (z : Z.carrier) :
    (image c X z).IsSupported p := by
  obtain ⟨σ, hσ⟩ := exists_perm c m
  exact perm_eq m hσ p ▸ isSupported_image_perm hσ hX z

include m in
/-- A representation vanishing at a vertex goes to one vanishing there. -/
theorem isZero_image {X : Rep G f} {p : Vert n} (hX : IsZero (X.obj p)) (z : Z.carrier) :
    IsZero ((image c X z).obj p) := by
  obtain ⟨σ, hσ⟩ := exists_perm c m
  exact perm_eq m hσ p ▸ isZero_image_perm m hσ hX z

include m in
/-- A morphism invertible at a vertex stays invertible there. -/
theorem isIso_image {X Y : Rep G f} (φ : X ⟶ Y) {p : Vert n} [IsIso (φ.app p)]
    (z : Z.carrier) : IsIso (((c.functor.functor.map φ).app z).app p) := by
  obtain ⟨σ, hσ⟩ := exists_perm c m
  exact perm_eq m hσ p ▸ isIso_image_perm m hσ φ z

include m in
/-- The functor into the monoidal category given by a vertex is an equivalence. -/
theorem isEquivalence_value (p : Vert n) : (value c (unitAt p) p).IsEquivalence := by
  obtain ⟨σ, hσ⟩ := exists_perm c m
  obtain ⟨d, ⟨i⟩, ⟨j⟩⟩ := exists_inverse_image_unitAt m hσ p
  rw [perm_eq m hσ p] at i j
  have : (tensorLeft ((image c (unitAt p) m).obj p)).IsEquivalence :=
    isEquivalence_tensorLeft_of_tensorIso i j
  have : (MonoidalRightAction.actionLeft C.carrier m ⋙ value c (unitAt p) p).IsEquivalence :=
    Functor.isEquivalence_of_iso (NatIso.ofComponents (fun x =>
      (Rep.ev p).mapIso (Functor.RightLinear.μᵣIso (c.functor.functor.obj (unitAt p)) m x))
      fun {x y} g => congrArg (fun t => Rep.Hom.app t p)
        (μᵣ_naturality_right (c.functor.functor.obj (unitAt p)) m g) :
      tensorLeft ((image c (unitAt p) m).obj p) ≅
        MonoidalRightAction.actionLeft C.carrier m ⋙ value c (unitAt p) p)
  exact Functor.isEquivalence_of_comp_left (MonoidalRightAction.actionLeft C.carrier m) _

end Composite

end

end FieldTheoryResults.Spherical.Gadget
