import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Extension
import Canon.Bridge.Proofs.FactorizationHomology.CubeCollage.Fold
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Parts
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RetractEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.SliceTwist

/-!
# An extension from cubes inverts exact morphisms

Let a section over cubes and families of pieces have colimit cocones on the cubes over every
family. Composition with an exact morphism that forgets no member is bijective on the maps from
cubes, so the section inverts it. A projection to some members has a section whose idempotent
forgets the cubes in the other members, so the section inverts it as soon as it inverts the
projections of families of cubes. So it inverts every exact morphism.

## Main results

* `FactorizationHomology.CubeCollage.isEquivalenceEdge_of_isExact`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (SegalGamma NerveSection coherentEdge underlyingHom)
open Canon.coherentNerve Canon.RelativeExtension

noncomputable section

namespace FactorizationHomology

universe u

variable {n : ℕ}

namespace FrFam

open Classical in
/-- The idempotent that keeps the members with a property. -/
def keep (K : FrFam.{0} n) (p : Fin K.card → Prop) : K ⟶ K :=
  ⟨fun i => if p i then Sum.inr ⟨i, Emb1.id _⟩ else Sum.inl PUnit.unit,
    fun i i' j e e' hne h h' => by
      have key : ∀ {a : Fin K.card} {ε : Emb1 (K.piece a) (K.piece j)},
          (if p a then (Sum.inr ⟨a, Emb1.id _⟩ : Slot _ K) else Sum.inl PUnit.unit) =
            Sum.inr ⟨j, ε⟩ → a = j := fun {a ε} h => by
        split_ifs at h
        · exact congrArg Sigma.fst (Sum.inr.inj h)
      exact (hne ((key h).trans (key h').symm)).elim⟩

variable {K L : FrFam.{0} n} {p : Fin K.card → Prop}

theorem keep_apply {i : Fin K.card} (h : p i) : (keep K p).1 i = Sum.inr ⟨i, Emb1.id _⟩ := by
  classical exact if_pos h

theorem keep_apply_of_not {i : Fin K.card} (h : ¬p i) : (keep K p).1 i = Sum.inl PUnit.unit := by
  classical exact if_neg h

theorem isRectilinear_keep (hK : Hom.IsRectilinear (𝟙 K)) : Hom.IsRectilinear (keep K p) :=
  fun i => by
    by_cases h : p i
    · exact (keep_apply h).symm ▸ hK i
    · exact (keep_apply_of_not h).symm ▸ trivial

/-- Idempotents commute with a morphism whose members keep their property. -/
theorem keep_comp_eq {q : Fin L.card → Prop} (f : K ⟶ L)
    (h : ∀ i j, Hom.index f i = some j → (p i ↔ q j)) : keep K p ≫ f = f ≫ keep L q := by
  refine Subtype.ext (funext fun i => ?_)
  rw [comp_val, comp_val]
  rcases hi : Hom.index f i with _ | j
  · rw [Hom.eq_inl_of_index f hi, Slot.comp_inl]
    by_cases hp : p i
    · rw [keep_apply hp]
      exact Slot.comp_inr_inl f.1 i _ (Hom.eq_inl_of_index f hi)
    · rw [keep_apply_of_not hp, Slot.comp_inl]
  · rw [Hom.emb_spec f hi]
    by_cases hp : p i
    · rw [keep_apply hp, Slot.comp_inr_inr f.1 i _ (Hom.emb_spec f hi),
        Slot.comp_inr_inr (keep L q).1 j _ (keep_apply ((h i j hi).1 hp)), Emb1.comp_id,
        Emb1.id_comp]
    · rw [keep_apply_of_not hp, Slot.comp_inl,
        Slot.comp_inr_inl (keep L q).1 j _ (keep_apply_of_not fun hq => hp ((h i j hi).2 hq))]

variable {m : ℕ} {e : Fin m → Fin K.card} (he : Function.Injective e)

theorem partProj_comp_partIncl_apply (a : Fin m) :
    (partProj K he ≫ partIncl K he).1 (e a) = Sum.inr ⟨e a, Emb1.id _⟩ := by
  rw [comp_val, partProj_apply]
  refine (Slot.comp_inr_inr (partIncl K he).1 a _ rfl).trans ?_
  exact congrArg (fun ε => (Sum.inr ⟨e a, ε⟩ : Slot _ K)) (Emb1.comp_id _)

theorem partProj_comp_partIncl_eq_keep :
    partProj K he ≫ partIncl K he = keep K fun i => ∃ a, e a = i := by
  refine Subtype.ext (funext fun i => ?_)
  by_cases h : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := h
    rw [partProj_comp_partIncl_apply he a, keep_apply ⟨a, rfl⟩]
  · rw [keep_apply_of_not h]
    push Not at h
    rw [comp_val, partProj_apply_of_forall K he h, Slot.comp_inl]

theorem index_partProj_comp_partIncl (a : Fin m) :
    (Hom.index (partProj K he) (e a)).bind (Hom.index (partIncl K he)) = some (e a) := by
  rw [show Hom.index (partProj K he) (e a) = some a from
    congrArg Slot.index (partProj_apply K he a)]
  rfl

end FrFam

namespace CubeCollage

theorem compAt_homVertex {X Y Z : CubeCollage n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    compAt (homVertex f) (homVertex g) = homVertex (f ≫ g) :=
  homAt_ext fun t => by rw [homAt_comp, homAt_homVertex, homAt_homVertex, homAt_homVertex]

theorem eId_eq_homVertex (X : CubeCollage n) :
    (eId SSet.{0} X).app (op ⦋0⦌) PUnit.unit = homVertex (𝟙 X) :=
  homAt_ext fun t => by rw [homAt_id, homAt_homVertex]

theorem familyHomMap_comp {X Y Z : FrFam.{0} n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (familyHomMap X Y) f ≫ (familyHomMap Y Z) g = (familyHomMap X Z) (f ≫ g) :=
  Subtype.ext rfl

variable {F : SegalGamma ⥤ SSet.{u}}
  {Φ : PartialSection (upMap.{u} (toGamma n).toNerve) F fun {_} _ ↦ True}
  (hF : ∀ c, SSet.Quasicategory (F.obj c))
  (hc : ∀ (X : FrFam.{0} n) (c : SegalGamma)
    (h : vertexObj (upMap.{u} (toGamma n).toNerve) (familyPoint X) ⟶ c),
    SSet.IsColimitCylinder
      (sliceCocone (upMap.{u} (toGamma n).toNerve) (P := IsCubesPoint) Φ (familyPoint X) h)
      (vertexValue (upMap.{u} (toGamma n).toNerve) Φ (familyPoint X) h))
  (hp : ∀ {k m : ℕ} {e : Fin m → Fin k} (he : Function.Injective e),
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (Φ.toNerveSection.app (m := op ⦋1⦌)
        (coherentEdge (homVertex (partProjHom (cubesObj n k) he))))))

theorem coherentEdge_familyArrow {X Y : FrFam.{0} n} (f : X ⟶ Y) :
    coherentEdge (familyArrow f) = arrowEdge (familyArrow f) :=
  (Canon.edge_ext (σ := arrowEdge (familyArrow f)) (τ := coherentEdge (familyArrow f))
    (congrArg Out.obj (dif_neg (show (0 : Fin 2) ≠ 1 by decide)))
    (objAt_pushed_of_last (φ := familyArrow f) rfl)
    ((edgeMap_arrowEdge (familyArrow f)).trans
      (heq_of_eq (Canon.edgeMap_coherentEdge _)).symm)).symm

/-- The edge of a morphism of families, in the collage. -/
theorem ofFrOp_app_ofNerve_mk₁ {X Y : FrFam.{0} n} (f : X ⟶ Y) :
    (ofFrOp n).app (op ⦋1⦌) ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      coherentEdge (familyArrow f) :=
  Canon.edge_ext rfl rfl (heq_of_eq (Eq.trans (homAt_ext fun _ => Subtype.ext rfl)
    (Canon.edgeMap_coherentEdge _).symm))

include hF hc in
/-- The section inverts exact morphisms that forget no member. -/
theorem isEquivalenceEdge_of_isExact_of_forall_ne_none {X Y : FrFam.{0} n} {f : X ⟶ Y}
    (hf : FrFam.Hom.IsExact f) (hne : ∀ i, FrFam.Hom.index f i ≠ none) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (Φ.toNerveSection.app (m := op ⦋1⦌) (coherentEdge (familyArrow f)))) := by
  have key : ∀ {σ τ : (nerve n).obj (op ⦋1⦌)}, σ = τ →
      (∀ (c : SegalGamma) (g : (baseChain (upMap.{u} (toGamma n).toNerve) (m := op ⦋1⦌)
        ⟨σ⟩).obj (Fin.last 1) ⟶ c), SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
          (Φ.val c (Canon.RelativeExtension.mk _ (m := op ⦋1⦌) ⟨σ⟩ g) trivial))) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.toNerveSection.app (m := op ⦋1⦌) τ)) := by
    rintro σ _ rfl hσ
    exact hσ _ (𝟙 _)
  refine key (coherentEdge_familyArrow f).symm fun c g => ?_
  have := hF c
  exact isEquivalenceEdge_val_arrowEdge_of_slicePush IsCubes (familyArrow f) Φ g (hc X c)
    fun g' _ => isColimitCylinder_slicePush IsCubes (familyArrow f)
      (fun hB L => bijective_comp_familyArrow hf hne hB L) (hc Y c g')

/-- Idempotents commute with the simplices of maps whose members keep their property. -/
theorem compAt_keep_eq {A B : CubeCollage n} {p : Fin (family A).card → Prop}
    {q : Fin (family B).card → Prop} {a : A ⟶ A} {b : B ⟶ B}
    (ha : a.1 = FrFam.keep (family A) p) (hb : b.1 = FrFam.keep (family B) q)
    {L : SimplexCategoryᵒᵖ} (f : (A ⟶[SSet.{0}] B).obj L)
    (h : ∀ i j, ((toGamma n).map f).toFun i = some j → (p i ↔ q j)) :
    compAt (constAt (homVertex a) L) f = compAt f (constAt (homVertex b) L) :=
  homAt_ext fun t => Subtype.ext (by
    rw [homAt_comp, homAt_comp, homAt_constAt, homAt_constAt]
    show a.1 ≫ (homAt f t).1 = (homAt f t).1 ≫ b.1
    rw [ha, hb]
    refine FrFam.keep_comp_eq (homAt f t).1 fun i j hij => h i j ?_
    exact (congrFun (congrArg SegalGamma.Hom.toFun (indexMap_homAt_eq f _ t)) i).trans hij)

/-- The idempotent of a projection, acting on the maps from cubes. -/
def partTwist {X : FrFam.{0} n} {m : ℕ} {e : Fin m → Fin X.card} (he : Function.Injective e) :
    SliceTwist (toGamma n) IsCubes (v := familyVertex X)
      (compAt (familyArrow (FrFam.partProj X he)) (familyArrow (FrFam.partIncl X he))) where
  endo {B} u :=
    homVertex (⟨FrFam.keep (family B) fun i => ∀ p, u.toFun i = some p → ∃ a, e a = p,
      fun hB _ => by
        rcases B with k | Z
        · exact FrFam.isRectilinear_keep (isRectilinear_id_cubes k)
        · exact Bool.noConfusion hB,
      id⟩ : B ⟶ B)
  comp_endo {A B} _ _ {L} f g :=
    compAt_keep_eq (p := fun i => ∀ p, ((toGamma n).map f ≫ g).toFun i = some p → ∃ a, e a = p)
      (q := fun j => ∀ p, g.toFun j = some p → ∃ a, e a = p) rfl rfl f fun i j hij =>
        forall_congr' fun p => imp_congr_left (by
          show (((toGamma n).map f).toFun i).bind g.toFun = some p ↔ _
          rw [hij, Option.bind_some])
  endo_comp {B} _ {L} f := by
    rw [show compAt (familyArrow (FrFam.partProj X he)) (familyArrow (FrFam.partIncl X he)) =
        homVertex ((familyHomMap X X) (FrFam.keep X fun i => ∃ a, e a = i)) from
      (compAt_homVertex _ _).trans (congrArg homVertex ((familyHomMap_comp _ _).trans
        (congrArg (familyHomMap X X) (FrFam.partProj_comp_partIncl_eq_keep he))))]
    exact compAt_keep_eq (B := familyObj X) rfl rfl f fun i j hij => ⟨fun h => h j hij,
      fun h p hp => (Option.some_injective _ (hij.symm.trans hp)) ▸ h⟩

theorem indexMap_toFun {X Y : CubeCollage n} (f : X ⟶ Y) :
    ((toGamma n).map (homVertex f)).toFun = FrFam.Hom.index f.1 :=
  congrArg (fun g : X ⟶ Y => FrFam.Hom.index g.1) (homAt_homVertex f _)

include hF hc hp in
/-- The section inverts the projections to some members. -/
theorem isEquivalenceEdge_partProj {X : FrFam.{0} n} {m : ℕ} {e : Fin m → Fin X.card}
    (he : Function.Injective e) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (Φ.toNerveSection.app (m := op ⦋1⦌) (coherentEdge (familyArrow (FrFam.partProj X he))))) := by
  classical
  let Y := FrFam.of (X.piece ∘ e)
  let φ := familyArrow (FrFam.partProj X he)
  let ψ := familyArrow (FrFam.partIncl X he)
  have hψφ : compAt ψ φ = (eId SSet.{0} (point (familyVertex Y))).app (op ⦋0⦌) PUnit.unit := by
    exact (compAt_homVertex _ _).trans ((congrArg homVertex ((familyHomMap_comp _ _).trans
      (congrArg (familyHomMap _ _) (FrFam.partIncl_comp_partProj X he)))).trans
        (eId_eq_homVertex (familyObj Y)).symm)
  let P := toGamma n
  let t : NerveSection (nerveMap P.underlying) F :=
    Φ.toNerveSection.pullback (Canon.CoherentInclusion.ofUnderlying (CubeCollage n)).ofNerve
  have happ : ∀ {A B : CubeCollage n} (a : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)) {c : SegalGamma}
      (k : P.obj B ⟶ c), (F.map k).app (op ⦋1⦌) (t.arrowValue (underlyingHom a)) =
        (F.map k).app (op ⦋1⦌) (Φ.toNerveSection.app (m := op ⦋1⦌) (coherentEdge a)) := by
    intro A B a c k
    have key : ∀ {σ τ : (nerve n).obj (op ⦋1⦌)}, σ = τ →
        ∀ (i : (NerveSection.chain P.toNerve σ).right ⟶ c)
          (j : (NerveSection.chain P.toNerve τ).right ⟶ c), i ≍ j →
          (F.map i).app (op ⦋1⦌) (Φ.toNerveSection.app (m := op ⦋1⦌) σ) =
            (F.map j).app (op ⦋1⦌) (Φ.toNerveSection.app (m := op ⦋1⦌) τ) := by
      rintro σ _ rfl i j h
      cases h
      rfl
    exact key (Canon.ofNerve_underlyingHom a) k k HEq.rfl
  -- The inclusion, pushed along the projection.
  have hψ : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map (P.map φ)).app (op ⦋1⦌)
      (t.arrowValue (underlyingHom ψ)))) := by
    have hlast : (baseChain (upMap.{u} P.toNerve) (m := op ⦋1⦌) ⟨arrowEdge ψ⟩).obj (Fin.last 1) =
        P.obj (point (familyVertex X)) :=
      congrArg P.obj (objAt_pushed_of_last (φ := ψ) rfl :
        Canon.coherentNerve.objAt (arrowEdge ψ) ⟨⟨Fin.last 1⟩⟩ = point (familyVertex X))
    let k : (baseChain (upMap.{u} P.toNerve) (m := op ⦋1⦌) ⟨arrowEdge ψ⟩).obj (Fin.last 1) ⟶
        P.obj (point (familyVertex Y)) := eqToHom hlast ≫ P.map φ
    have := hF (P.obj (point (familyVertex Y)))
    have hv := isEquivalenceEdge_val_arrowEdge_of_slicePush IsCubes ψ Φ k (hc Y _) fun g hg => by
      obtain rfl : g = P.map φ := eq_of_heq (hg.trans (eqToHom_comp_heq _ _))
      refine isColimitCylinder_slicePush_of_twist (partTwist he) hψφ Φ _ (hc X _ _) fun B hB u => ?_
      obtain ⟨l, rfl⟩ : ∃ l, B = cubesObj n l := by
        rcases B with l | Z
        exacts [⟨l, rfl⟩, Bool.noConfusion hB]
      let σ := Fintype.equivFin {i : Fin l // ∀ p, u.toFun i = some p → ∃ a, e a = p}
      have he' : Function.Injective (Subtype.val ∘ σ.symm) :=
        Subtype.val_injective.comp σ.symm.injective
      have hr : ∀ i, (∃ a, (Subtype.val ∘ σ.symm) a = i) ↔
          ∀ p, u.toFun i = some p → ∃ a, e a = p := fun i =>
        ⟨fun ⟨a, ha⟩ => ha ▸ (σ.symm a).2, fun h =>
          ⟨σ ⟨i, h⟩, congrArg Subtype.val (σ.symm_apply_apply _)⟩⟩
      let R := CubeCollage.part (cubesObj n l) he'
      have hR : (partTwist he).endo u = R.idem (op ⦋0⦌) := homAt_ext fun t' => Subtype.ext (by
        rw [show R.idem (op ⦋0⦌) =
            compAt (constAt (homVertex (partProjHom (cubesObj n l) he')) (op ⦋0⦌))
              (constAt (homVertex (partInclHom (cubesObj n l) he')) (op ⦋0⦌)) from rfl,
          homAt_comp, homAt_constAt,
          homAt_constAt]
        show (homAt (homVertex _) t').1 = _
        rw [homAt_homVertex]
        exact (congrArg (FrFam.keep (cubes n l)) (funext fun i => propext (hr i).symm)).trans
          (FrFam.partProj_comp_partIncl_eq_keep (K := cubes n l) he').symm)
      rw [hR]
      refine Φ.toNerveSection.isEquivalenceEdge_idem hF R (hp he') _ ?_
      refine SegalGamma.Hom.ext (funext fun i => ?_)
      show (((toGamma n).map (homVertex (partProjHom (cubesObj n l) he'))).toFun i).bind
          (fun a => (((toGamma n).map (homVertex (partInclHom (cubesObj n l) he'))).toFun a).bind
            (u ≫ P.map φ).toFun) = (u ≫ P.map φ).toFun i
      rw [indexMap_toFun, indexMap_toFun]
      refine (Option.bind_assoc _ _ _).symm.trans ?_
      by_cases hi : ∀ p, u.toFun i = some p → ∃ a, e a = p
      · obtain ⟨a, rfl⟩ := (hr i).2 hi
        exact (congrArg (Option.bind · _)
          (FrFam.index_partProj_comp_partIncl (K := cubes n l) he' a)).trans rfl
      · have h0 : FrFam.Hom.index (partProjHom (cubesObj n l) he').1 i = none :=
          FrFam.index_partProj_eq_none (X := cubes n l) he' fun a ha => hi ((hr i).1 ⟨a, ha⟩)
        push Not at hi
        obtain ⟨p, hp₁, hp₂⟩ := hi
        rw [h0]
        show none = (u.toFun i).bind ((toGamma n).map φ).toFun
        rw [hp₁]
        exact ((congrFun (indexMap_toFun
          ((familyHomMap X (FrFam.of (X.piece ∘ e))) (FrFam.partProj X he))) p).trans
          (FrFam.index_partProj_eq_none he hp₂)).symm
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ hv
    refine (Φ.val_eq_toNerveSection _).trans ((?_ : _ = _).trans (happ ψ (P.map φ)).symm)
    have key : ∀ {σ τ : (nerve n).obj (op ⦋1⦌)}, σ = τ →
        ∀ (a : (NerveSection.chain P.toNerve σ).right ⟶ P.obj (point (familyVertex Y)))
          (b : (NerveSection.chain P.toNerve τ).right ⟶ P.obj (point (familyVertex Y))), a ≍ b →
          (F.map a).app (op ⦋1⦌) (Φ.toNerveSection.app (m := op ⦋1⦌) σ) =
            (F.map b).app (op ⦋1⦌) (Φ.toNerveSection.app (m := op ⦋1⦌) τ) := by
      rintro σ _ rfl a b h
      cases h
      rfl
    exact key (coherentEdge_familyArrow (FrFam.partIncl X he)).symm _ _
      ((heq_of_eq (lastHom_mk _ _)).trans (eqToHom_comp_heq _ _))
  -- The triangle over the inclusion and the projection.
  obtain ⟨w, h₀, h₁, h₂⟩ := t.exists_triangle (underlyingHom ψ) (underlyingHom φ)
  have := hF (P.obj (point (familyVertex Y)))
  have hid : underlyingHom ψ ≫ underlyingHom φ = 𝟙 _ := by
    rw [Canon.underlyingHom_comp, hψφ, Canon.underlyingHom_eId]
  have hmap : P.underlying.map (underlyingHom φ) = P.map φ :=
    congrArg P.map (homAt_ext fun t' =>
      (homAt_constAt ((familyHomMap X (FrFam.of (X.piece ∘ e))) (FrFam.partProj X he))
        (L := op ⦋0⦌) t').trans
        (homAt_homVertex _ t').symm)
  have h := (Canon.isEquivalenceEdge_triangle_left w (by rw [h₂, hmap]; exact hψ)).2 (by
    rw [h₁, hid]
    exact t.isEquivalenceEdge_arrowValue_id _)
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ h
  have hh := happ φ (𝟙 _)
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app] at hh
  exact h₀.trans hh

include hF hc hp in
/-- The section inverts exact morphisms. -/
theorem isEquivalenceEdge_of_isExact {X Y : FrFam.{0} n} {f : X ⟶ Y}
    (hf : FrFam.Hom.IsExact f) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (Φ.toNerveSection.app (m := op ⦋1⦌) (coherentEdge (familyArrow f)))) := by
  obtain ⟨m, e, he, g, rfl, hg, hgne⟩ := hf.exists_eq_partProj_comp
  let P := toGamma n
  let t : NerveSection (nerveMap P.underlying) F :=
    Φ.toNerveSection.pullback (Canon.CoherentInclusion.ofUnderlying (CubeCollage n)).ofNerve
  have happ : ∀ {A B : CubeCollage n} (a : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)),
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
        (Φ.toNerveSection.app (m := op ⦋1⦌) (coherentEdge a))) ↔
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue (underlyingHom a))) := by
    intro A B a
    have key : ∀ {σ τ : (nerve n).obj (op ⦋1⦌)}, σ = τ →
        (SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.toNerveSection.app (m := op ⦋1⦌) σ)) ↔
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (Φ.toNerveSection.app (m := op ⦋1⦌) τ))) := by
      rintro σ _ rfl
      exact Iff.rfl
    exact key (Canon.ofNerve_underlyingHom a).symm
  rw [show familyArrow (FrFam.partProj X he ≫ g) =
      compAt (familyArrow (FrFam.partProj X he)) (familyArrow g) from
    ((congrArg homVertex (familyHomMap_comp _ _).symm).trans (compAt_homVertex _ _).symm), happ,
    ← Canon.underlyingHom_comp]
  exact (t.isEquivalenceEdge_comp_iff_of_left hF _ _
    ((happ _).1 (isEquivalenceEdge_partProj hF hc hp he))).1
      ((happ _).1 (isEquivalenceEdge_of_isExact_of_forall_ne_none hF hc hg hgne))

end CubeCollage

end FactorizationHomology
