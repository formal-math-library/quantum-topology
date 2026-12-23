import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TriplesEnd
import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Restricting the ends of a mapping object

A monomorphism `j : N' ⟶ N` over a quasicategory induces a left fibration on mapping objects into a
left fibration `W`. If at every point restriction along `j` is a trivial fibration on maps into `W`
out of the arrows out of that point, this left fibration is trivial, and then restriction along the
product of `j` with any left fibration is a trivial fibration on maps into `W`. This is descent for
maps into `W`: it is enough to test it on corepresentables.

## Main results

* `InfinityCat.mappingFibration.leftFibrations_precomp`
* `InfinityCat.mappingFibration.rlp_precomp_of_restricts`
* `InfinityCat.mappingFibration.rlp_restrict_pairs`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N N' W T T' : Over S} (j : N' ⟶ N)

/-- The map of triples of a map of ends is the functoriality in the ends. -/
theorem arrowsOutMap_left (T : Over S) :
    ((arrowsOutMap j).app T).left = endMap T.hom j.left (Over.w j) := by
  refine triples_ext ?_ ?_ ?_
  · refine Eq.trans ?_ (endMap_point _ _ _).symm
    exact (pullback.lift_fst_assoc _ _ _ _)
  · refine Eq.trans ?_ (endMap_arrow _ _ _).symm
    exact (pullback.lift_fst_assoc _ _ _ _)
  · refine Eq.trans ?_ (endMap_end _ _ _).symm
    exact pullback.lift_snd _ _ _

/-- The correspondence takes restriction of the ends to precomposition. -/
theorem ofAdjunct_precomp (g : (arrowsOut N).obj T ⟶ W) :
    ofAdjunct ((arrowsOutMap j).app T ≫ g) = ofAdjunct g ≫ precomp j W := by
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n ↦
    ConcreteCategory.hom_ext _ _ fun t ↦ ?_))
  exact congrArg (MappingSimplex.mk _) ((arrowsOutMap j).naturality_assoc _ _)

/-- The adjunct of a restricted map is the restricted adjunct. -/
theorem adjunctMap_precomp (f : T ⟶ mappingFibration N W) :
    adjunctMap (f ≫ precomp j W) = endMap T.hom j.left (Over.w j) ≫ adjunctMap f := by
  have h : adjunct (f ≫ precomp j W) = (arrowsOutMap j).app T ≫ adjunct f := by
    refine (homEquiv (N := N') (W := W)).symm.injective ?_
    exact (ofAdjunct_adjunct _).trans ((congrArg (· ≫ precomp j W) (ofAdjunct_adjunct f).symm).trans
      (ofAdjunct_precomp j (adjunct f)).symm)
  exact (congrArg CommaMorphism.left h).trans
    (congrArg (· ≫ adjunctMap f) (arrowsOutMap_left j T))

/-- The adjunct is natural in the simplicial set over the base. -/
theorem adjunctMap_comp (k : T' ⟶ T) (f : T ⟶ mappingFibration N W) :
    adjunctMap (k ≫ f) = arrowTriplesMap k.left (Over.w k) N.hom ≫ adjunctMap f :=
  (congrArg CommaMorphism.left (adjunct_comp k f)).trans
    (congrArg (· ≫ adjunctMap f) (arrowsOut_map_left_eq N k))

/-- Maps to the mapping object are known by the maps out of triples. -/
theorem hom_ext_adjunctMap {f g : T ⟶ mappingFibration N W} (h : adjunctMap f = adjunctMap g) :
    f = g :=
  (homEquiv (N := N) (W := W)).injective (Over.OverMorphism.ext h)

/-- The adjunct of the map given by a map out of triples. -/
theorem adjunctMap_ofAdjunct (g : (arrowsOut N).obj T ⟶ W) : adjunctMap (ofAdjunct g) = g.left :=
  congrArg CommaMorphism.left (adjunct_ofAdjunct g)

/-- **Restriction of the ends along a monomorphism is a left fibration.** -/
theorem leftFibrations_precomp [SSet.Quasicategory S] [Mono j.left]
    (hW : SSet.leftFibrations W.hom) : SSet.leftFibrations (precomp j W).left := by
  rintro _ _ _ ⟨k, hk⟩
  refine ⟨fun {f b} sq ↦ ?_⟩
  rename_i n
  let C : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, k]
  let σ : (Δ[n + 1] : SSet.{u}) ⟶ S := b ≫ (mappingFibration N' W).hom
  let TΔ : Over S := Over.mk σ
  let TΛ : Over S := Over.mk (C.ι ≫ σ)
  let c : TΛ ⟶ TΔ := Over.homMk C.ι rfl
  let bΔ : TΔ ⟶ mappingFibration N' W := Over.homMk b rfl
  let fΛ : TΛ ⟶ mappingFibration N W := Over.homMk f (by
    refine (congrArg (f ≫ ·) (Over.w (precomp j W)).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq.w).trans (Category.assoc _ _ _)))
  have hc : fΛ ≫ precomp j W = c ≫ bΔ := Over.OverMorphism.ext sq.w
  have huv : endMap TΛ.hom j.left (Over.w j) ≫ adjunctMap fΛ =
      arrowTriplesMap c.left (Over.w c) N'.hom ≫ adjunctMap bΔ :=
    (adjunctMap_precomp j fΛ).symm.trans ((congrArg adjunctMap hc).trans (adjunctMap_comp c bΔ))
  obtain ⟨t, ht, htw⟩ := exists_desc_triplesUnion (p := W.hom) σ C j.left (Over.w j)
    (adjunctMap (T := TΛ) fΛ) (adjunctMap (T := TΔ) bΔ) (adjunctMap_hom (T := TΛ) fΛ)
    (adjunctMap_hom (T := TΔ) bΔ) huv
  obtain ⟨w, hw, hwt⟩ := exists_extension_triplesUnion_of_horn hW k hk σ N.hom _ t ht
  obtain ⟨hwF, hwG⟩ := htw w hwt
  let g : (arrowsOut N).obj TΔ ⟶ W := Over.homMk w hw
  refine ⟨⟨⟨(ofAdjunct g).left, ?_, ?_⟩⟩⟩
  · refine congrArg CommaMorphism.left (hom_ext_adjunctMap (f := c ≫ ofAdjunct g) (g := fΛ) ?_)
    rw [adjunctMap_comp, adjunctMap_ofAdjunct]
    exact hwF
  · refine congrArg CommaMorphism.left
      (hom_ext_adjunctMap (f := ofAdjunct g ≫ precomp j W) (g := bΔ) ?_)
    rw [adjunctMap_precomp, adjunctMap_ofAdjunct]
    exact hwG

/-- The map out of the product with the triples of `T` given by a map out of `T ⊗ P` to the mapping
object. -/
def productAdjunct {P : SSet.{u}} (T : Over S) (u : T.left ⊗ P ⟶ (mappingFibration N W).left)
    (hu : u ≫ (mappingFibration N W).hom = fst _ _ ≫ T.hom) :
    arrowTriples T.hom N.hom ⊗ P ⟶ W.left :=
  mergeTriples T.hom N.hom P ≫
    adjunctMap (T := Over.mk (fst T.left P ≫ T.hom)) (Over.homMk u hu)

/-- The product adjunct lies over the base. -/
theorem productAdjunct_hom {P : SSet.{u}} (T : Over S)
    (u : T.left ⊗ P ⟶ (mappingFibration N W).left)
    (hu : u ≫ (mappingFibration N W).hom = fst _ _ ≫ T.hom) :
    productAdjunct T u hu ≫ W.hom = fst _ _ ≫ arrowTriples.hom T.hom N.hom :=
  (Category.assoc _ _ _).trans ((congrArg (mergeTriples T.hom N.hom P ≫ ·)
    (adjunctMap_hom (T := Over.mk (fst T.left P ≫ T.hom)) (Over.homMk u hu))).trans
      (mergeTriples_hom _ _ _))

/-- The map of triples of a product is recovered by splitting. -/
theorem splitTriples_productAdjunct {P : SSet.{u}} (T : Over S)
    (u : T.left ⊗ P ⟶ (mappingFibration N W).left)
    (hu : u ≫ (mappingFibration N W).hom = fst _ _ ≫ T.hom) :
    splitTriples T.hom N.hom P ≫ productAdjunct T u hu =
      adjunctMap (T := Over.mk (fst T.left P ≫ T.hom)) (Over.homMk u hu) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (splitTriples_mergeTriples _ _ _)).trans (Category.id_comp _))

/-- Two maps of products of triples agree when they do after splitting. -/
theorem product_hom_ext {P X : SSet.{u}} {T : Over S} {N : Over S}
    {g g' : arrowTriples T.hom N.hom ⊗ P ⟶ X}
    (h : splitTriples T.hom N.hom P ≫ g = splitTriples T.hom N.hom P ≫ g') : g = g' := by
  have h' := congrArg (mergeTriples T.hom N.hom P ≫ ·) h
  simp only [← Category.assoc, mergeTriples_splitTriples, Category.id_comp] at h'
  exact h'

/-- Lifting problems of restriction of the ends against a product with `T` have solutions when
restriction on maps out of the triples of `T` lifts. -/
theorem exists_lift_precomp {P Q : SSet.{u}} (a : P ⟶ Q) (T : Over S)
    (h : HasLiftingProperty a (LeftLocalization.restr ((arrowsOutMap j).app T) W))
    (u : T.left ⊗ P ⟶ (mappingFibration N W).left) (v : T.left ⊗ Q ⟶ (mappingFibration N' W).left)
    (hu : u ≫ (mappingFibration N W).hom = fst _ _ ≫ T.hom)
    (hv : v ≫ (mappingFibration N' W).hom = fst _ _ ≫ T.hom)
    (huv : u ≫ (precomp j W).left = (T.left ◁ a) ≫ v) :
    ∃ w : T.left ⊗ Q ⟶ (mappingFibration N W).left,
      (T.left ◁ a) ≫ w = u ∧ w ≫ (precomp j W).left = v := by
  let TP : Over S := Over.mk (fst T.left P ≫ T.hom)
  let TQ : Over S := Over.mk (fst T.left Q ≫ T.hom)
  let k : TP ⟶ TQ := Over.homMk (T.left ◁ a) (whiskerLeft_fst_assoc _ _ _)
  let fu : TP ⟶ mappingFibration N W := Over.homMk u hu
  let fv : TQ ⟶ mappingFibration N' W := Over.homMk v hv
  have hk : fu ≫ precomp j W = k ≫ fv := Over.OverMorphism.ext huv
  have e : endMap TP.hom j.left (Over.w j) ≫ adjunctMap fu =
      arrowTriplesMap k.left (Over.w k) N'.hom ≫ adjunctMap fv :=
    (adjunctMap_precomp j fu).symm.trans ((congrArg adjunctMap hk).trans (adjunctMap_comp k fv))
  have hcompat : (endMap T.hom j.left (Over.w j) ▷ P) ≫ productAdjunct T u hu =
      (arrowTriples T.hom N'.hom ◁ a) ≫ productAdjunct T v hv := by
    refine product_hom_ext ?_
    rw [← Category.assoc, ← endMap_splitTriples, Category.assoc, splitTriples_productAdjunct,
      ← Category.assoc, ← arrowTriplesMap_whiskerLeft_splitTriples, Category.assoc,
      splitTriples_productAdjunct]
    exact e
  obtain ⟨w, hw, hwu, hwv⟩ := LeftLocalization.exists_extension h (productAdjunct T u hu)
    (productAdjunct T v hv) (productAdjunct_hom T u hu) (productAdjunct_hom T v hv)
    ((congrArg (fun f ↦ (f ▷ P) ≫ productAdjunct T u hu) (arrowsOutMap_left j T)).trans hcompat)
  rw [arrowsOutMap_left] at hwv
  let g : (arrowsOut N).obj TQ ⟶ W := Over.homMk (splitTriples T.hom N.hom Q ≫ w) (by
    rw [Category.assoc]
    exact (congrArg (splitTriples T.hom N.hom Q ≫ ·) hw).trans (splitTriples_hom _ _ _))
  refine ⟨(ofAdjunct g).left,
    congrArg CommaMorphism.left (hom_ext_adjunctMap (f := k ≫ ofAdjunct g) (g := fu) ?_),
    congrArg CommaMorphism.left
      (hom_ext_adjunctMap (f := ofAdjunct g ≫ precomp j W) (g := fv) ?_)⟩
  · rw [adjunctMap_comp, adjunctMap_ofAdjunct, ← splitTriples_productAdjunct T u hu, ← hwu]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w)
      (arrowTriplesMap_whiskerLeft_splitTriples T.hom N.hom a)).trans (Category.assoc _ _ _))
  · rw [adjunctMap_precomp, adjunctMap_ofAdjunct, ← splitTriples_productAdjunct T v hv, ← hwv]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w)
      (endMap_splitTriples T.hom N.hom j.left (Over.w j))).trans (Category.assoc _ _ _))

/-- **Restriction of the ends is a trivial fibration when it is at every point.** If at every
point of the base restriction along `j` is a trivial fibration on maps into `W` out of the arrows
from that point, so is restriction of the ends on mapping objects. -/
theorem rlp_precomp_of_restricts [SSet.Quasicategory S] [Mono j.left]
    (hW : SSet.leftFibrations W.hom)
    (h : ∀ s : S _⦋0⦌, LeftLocalization.Restricts
      ((arrowsOutMap j).app (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))) W) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp j W).left := by
  refine (leftFibrations_precomp j hW).rlp_monomorphisms_of_fibres fun t n u hu ↦ ?_
  let s : S _⦋0⦌ := (mappingFibration N' W).hom.app _ t
  let T : Over S := Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  let a : (∂Δ[n] : SSet.{u}) ⟶ Δ[n] := ∂Δ[n].ι
  let pt : ∀ K : SSet.{u}, K ⟶ T.left := fun K ↦ SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hl : HasLiftingProperty a (LeftLocalization.restr ((arrowsOutMap j).app T) W) :=
    h s a (MorphismProperty.monomorphisms.infer_property _)
  have hN : u ≫ (mappingFibration N W).hom = SSet.const s := by
    rw [← Over.w (precomp j W), ← Category.assoc, hu, SSet.const_comp]
  obtain ⟨w, hwu, hwv⟩ := exists_lift_precomp j a T hl (snd _ _ ≫ u) (SSet.const t)
    (by
      rw [Category.assoc, hN]
      exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)
    ((SSet.const_comp _ _).trans (SSet.comp_const _ _).symm)
    (by rw [Category.assoc, hu, SSet.comp_const, SSet.comp_const])
  refine ⟨lift (pt _) (𝟙 _) ≫ w, ?_, by rw [Category.assoc, hwv, SSet.comp_const]⟩
  rw [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  refine Eq.trans ?_ ((congrArg (lift (pt _) (𝟙 _) ≫ ·) hwu).trans (lift_snd_assoc _ _ _))
  rw [← Category.assoc, lift_whiskerLeft, Category.id_comp]

/-- When restriction of the ends is a trivial fibration, so is restriction along `j` on maps out of
the triples of any simplicial set over the base. -/
theorem restricts_arrowsOutMap (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp j W).left)
    (T : Over S) : LeftLocalization.Restricts ((arrowsOutMap j).app T) W := by
  intro P Q a ha
  have : Mono a := ha
  refine LeftLocalization.hasLiftingProperty_restr _ _ _ fun u v hu hv huv ↦ ?_
  let TP : Over S := Over.mk (fst T.left P ≫ T.hom)
  let TQ : Over S := Over.mk (fst T.left Q ≫ T.hom)
  let k : TP ⟶ TQ := Over.homMk (T.left ◁ a) (whiskerLeft_fst_assoc _ _ _)
  let gu : (arrowsOut N).obj TP ⟶ W := Over.homMk (splitTriples T.hom N.hom P ≫ u) (by
    rw [Category.assoc]
    exact (congrArg (splitTriples T.hom N.hom P ≫ ·) hu).trans (splitTriples_hom _ _ _))
  let gv : (arrowsOut N').obj TQ ⟶ W := Over.homMk (splitTriples T.hom N'.hom Q ≫ v) (by
    rw [Category.assoc]
    exact (congrArg (splitTriples T.hom N'.hom Q ≫ ·) hv).trans (splitTriples_hom _ _ _))
  rw [arrowsOutMap_left] at huv
  have e : ofAdjunct gu ≫ precomp j W = k ≫ ofAdjunct gv := by
    refine hom_ext_adjunctMap ?_
    rw [adjunctMap_precomp, adjunctMap_comp, adjunctMap_ofAdjunct, adjunctMap_ofAdjunct]
    change endMap TP.hom j.left (Over.w j) ≫ splitTriples T.hom N.hom P ≫ u =
      arrowTriplesMap (T.left ◁ a) (whiskerLeft_fst_assoc _ _ _) N'.hom ≫
        splitTriples T.hom N'.hom Q ≫ v
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u)
      (endMap_splitTriples T.hom N.hom j.left (Over.w j))).trans ((Category.assoc _ _ _).trans
        ((congrArg (splitTriples T.hom N'.hom P ≫ ·) huv).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ v)
            (arrowTriplesMap_whiskerLeft_splitTriples T.hom N'.hom a).symm).trans
              (Category.assoc _ _ _))))))
  have sq : CommSq (ofAdjunct gu).left (T.left ◁ a) (precomp j W).left (ofAdjunct gv).left :=
    ⟨congrArg CommaMorphism.left e⟩
  have : Mono (T.left ◁ a) := (NatTrans.mono_iff_mono_app _).2 fun d ↦ (mono_iff_injective _).2
    fun x y e ↦ Prod.ext (congrArg Prod.fst e :)
      ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app a).1 inferInstance d)
        (congrArg Prod.snd e :))
  have := h (T.left ◁ a) (MorphismProperty.monomorphisms.infer_property _)
  have hW' : sq.lift ≫ (mappingFibration N W).hom = TQ.hom := by
    rw [← Over.w (precomp j W), ← Category.assoc, sq.fac_right]
    exact Over.w (ofAdjunct gv)
  refine ⟨productAdjunct T sq.lift hW', productAdjunct_hom T _ hW', ?_, ?_⟩
  · refine product_hom_ext ?_
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ productAdjunct T sq.lift hW')
      (arrowTriplesMap_whiskerLeft_splitTriples T.hom N.hom a).symm).trans
        ((Category.assoc _ _ _).trans (congrArg
          (arrowTriplesMap (T.left ◁ a) (whiskerLeft_fst_assoc _ _ _) N.hom ≫ ·)
          (splitTriples_productAdjunct T sq.lift hW'))))).trans ?_
    refine (adjunctMap_comp k (Over.homMk (U := TQ) sq.lift hW')).symm.trans
      ((congrArg adjunctMap (?_ : _ = ofAdjunct gu)).trans (adjunctMap_ofAdjunct gu))
    exact Over.OverMorphism.ext sq.fac_left
  · rw [arrowsOutMap_left]
    refine product_hom_ext ?_
    rw [← Category.assoc, ← endMap_splitTriples, Category.assoc, splitTriples_productAdjunct]
    refine (adjunctMap_precomp j (Over.homMk (U := TQ) sq.lift hW')).symm.trans
      ((congrArg adjunctMap (?_ : _ = ofAdjunct gv)).trans (adjunctMap_ofAdjunct gv))
    exact Over.OverMorphism.ext sq.fac_right

/-- The product of a map of ends with `T` over the base. -/
def pairsEnd (T : Over S) : pullback T.hom N'.hom ⟶ pullback T.hom N.hom :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ j.left)
    (by rw [Category.assoc, Over.w j, pullback.condition])

/-- The product of a map of ends with `T` lies over the base. -/
theorem pairsEnd_hom (T : Over S) :
    pairsEnd j T ≫ pullback.snd T.hom N.hom ≫ N.hom = pullback.snd T.hom N'.hom ≫ N'.hom := by
  rw [pairsEnd, pullback.lift_snd_assoc, Category.assoc, Over.w j]

/-- The product of a monomorphism with `T` is a monomorphism. -/
theorem mono_pairsEnd [Mono j.left] (T : Over S) : Mono (pairsEnd j T) := by
  refine ⟨fun a b h ↦ pullback.hom_ext ?_ ((cancel_mono j.left).1 ?_)⟩
  · have h' := h =≫ pullback.fst T.hom N.hom
    simp only [pairsEnd, Category.assoc, pullback.lift_fst] at h'
    exact h'
  · have h' := h =≫ pullback.snd T.hom N.hom
    simp only [pairsEnd, Category.assoc, pullback.lift_snd] at h'
    exact (Category.assoc _ _ _).trans (h'.trans (Category.assoc _ _ _).symm)

/-- Constant arrows commute with the functoriality in the ends. -/
theorem constTriple_endMap (T : Over S) :
    constTriple T.hom N'.hom ≫ endMap T.hom j.left (Over.w j) =
      pairsEnd j T ≫ constTriple T.hom N.hom := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, endMap_point, constTriple_point, Category.assoc, constTriple_point,
      pairsEnd, pullback.lift_fst]
  · rw [Category.assoc, endMap_arrow, constTriple_arrow, Category.assoc, constTriple_arrow,
      pairsEnd, pullback.lift_fst_assoc]
  · rw [Category.assoc, endMap_end, Category.assoc, constTriple_end, pairsEnd, pullback.lift_snd,
      ← Category.assoc, constTriple_end]

/-- **Descent from the points.** If at every point restriction along a monomorphism `j` is a
trivial fibration on maps into `W` out of the arrows from that point, then restriction along the
product of `j` with a left fibration is a trivial fibration on maps over the base into `W`. -/
theorem rlp_restrict_pairs [SSet.Quasicategory S] [Mono j.left]
    (hW : SSet.leftFibrations W.hom)
    (h : ∀ s : S _⦋0⦌, LeftLocalization.Restricts
      ((arrowsOutMap j).app (Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))) W)
    (T : Over S) (hT : SSet.leftFibrations T.hom) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (InfinityCat.mapOver.precomp (pairsEnd j T) (pairsEnd_hom j T) W.hom) := by
  have := mono_pairsEnd j T
  have := hW.fibration_precomp (pairsEnd j T) (pairsEnd_hom j T)
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence ?_
  have h' : (MorphismProperty.monomorphisms SSet.{u}).rlp (InfinityCat.mapOver.precomp
      (endMap T.hom j.left (Over.w j)) (endMap_hom _ _ _) W.hom) := by
    have h₀ := restricts_arrowsOutMap j (rlp_precomp_of_restricts j hW h) T
    simp only [LeftLocalization.Restricts, LeftLocalization.restr, arrowsOutMap_left] at h₀
    exact h₀
  have hR := CobordismLow.isWeakEquivalence_of_rlp fun i _ ↦
    h' i (MorphismProperty.monomorphisms.infer_property i)
  have hc := isWeakEquivalence_precomp_constTriple T.hom hT N.hom W.hom
  have hc' := isWeakEquivalence_precomp_constTriple T.hom hT N'.hom W.hom
  refine hc.of_comp_left ?_
  rw [precomp_comp]
  have key := hR.comp hc'
  rw [precomp_comp] at key
  simpa only [constTriple_endMap j T] using key

end InfinityCat.mappingFibration
