import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.SectionQuasicategory
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.EquivalenceInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ProductInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationEquivalence

/-!
# Quasicategories of sections inverting a set of edges

The sections sending given edges to equivalences form a quasicategory, functorially in the diagram.
A levelwise trivial fibration of diagrams gives a trivial fibration of them, a map with levelwise
lifts up to invertible homotopy a categorical equivalence, and a product of diagrams their product.

## Main definitions

* `Canon.NerveSection.invertingPart`, `Canon.NerveSection.invertingMap`

## Main results

* `Canon.NerveSection.isCategoricalEquivalence_invertingMap`
* `Canon.NerveSection.isCategoricalEquivalence_lift_invertingMap`
-/

open CategoryTheory MonoidalCategory Limits Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon.NerveSection

variable {I : Type} [SmallCategory I] {T : SSet.{0}} {p : T ⟶ nerve I} {F G H : I ⥤ SSet.{u}}
  (E : Set (T _⦋1⦌))

/-- A section sends the edges of `E` to equivalences. -/
def InvertsOn (s : NerveSection p F) : Prop :=
  ∀ e ∈ E, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) e))

variable {E} in
theorem InvertsOn.push {s : NerveSection p F} (hs : InvertsOn E s) (φ : F ⟶ G) :
    InvertsOn E (s.push φ) :=
  fun e he ↦ SSet.isEquivalenceEdge_mk'_app (hs e he) _

variable (p F) in
/-- The sections over simplices sending `E` to equivalences at every vertex. -/
abbrev invertingPart : (sectionSpace p F).Subcomplex :=
  sectionPart p F (InvertsOn E)

/-- A map of diagrams gives a map of the quasicategories of sections inverting `E`. -/
def invertingMap (φ : F ⟶ G) :
    (invertingPart p F E : SSet.{u}) ⟶ (invertingPart p G E : SSet.{u}) :=
  SSet.Subcomplex.lift ((invertingPart p F E).ι ≫ pushSpace φ) (by
    rintro m _ ⟨⟨t, ht⟩, rfl⟩
    exact mem_sectionPart_iff.2 fun b ↦ (mem_sectionPart_iff.1 ht b).push φ)

variable (p F) in
theorem invertingMap_id : invertingMap (p := p) E (𝟙 F) = 𝟙 _ := rfl

theorem invertingMap_comp (φ : F ⟶ G) (ψ : G ⟶ H) :
    invertingMap (p := p) E (φ ≫ ψ) = invertingMap E φ ≫ invertingMap E ψ := rfl

variable (φ : F ⟶ G)

/-- A levelwise trivial fibration gives a trivial fibration of sections inverting `E`. -/
theorem rlp_invertingMap (hφ : ∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp (φ.app c)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (invertingMap (p := p) E φ) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {f t} sq ↦ ?_⟩
  let A : NerveSection (fst T (SSet.stdSimplex.{0}.obj ⦋m⦌) ≫ p) G := (SSet.yonedaEquiv t).1
  let Q := lowerSubcomplex (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex)
  let u := uncurrySpace (f ≫ (invertingPart p F E).ι)
  let S : (T ⊗ (Δ[m] : SSet.{0})).Subcomplex := Q.preimage (snd _ _)
  let ψ : (S : SSet) ⟶ T ⊗ (Q : SSet.{0}) :=
    lift (S.ι ≫ fst _ _) (SSet.Subcomplex.lift (S.ι ≫ snd _ _) (by
      rintro k _ ⟨z, rfl⟩
      exact z.2))
  let s₀ : NerveSection (S.ι ≫ fst T (Δ[m] : SSet.{0}) ≫ p) F := u.pullback ψ
  have hA : ∀ {k} (b : (Q : SSet.{0}).obj k) (x : T.obj k),
      (φ.app _).app k (u.app ((x, b) : (T ⊗ (Q : SSet.{0})).obj k)) =
        A.app ((x, b.1) : (T ⊗ (Δ[m] : SSet.{0})).obj k) := fun {k} b x ↦ by
    have e := congrArg (fun s : (invertingPart p G E : SSet.{u}).obj k ↦ (s.1).app
      ((x, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) : (T ⊗ SSet.stdSimplex.obj k.unop).obj k))
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w k) (raiseSimplex b))
    refine e.trans ?_
    have e' : t.app k (raiseSimplex b).1 =
        (invertingPart p G E : SSet.{u}).map (SSet.stdSimplex.objEquiv b.1).op
          (SSet.yonedaEquiv t) := by
      conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply t]
      rfl
    refine (congrArg (fun s : (invertingPart p G E : SSet.{u}).obj k ↦ (s.1).app
      ((x, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)) : (T ⊗ SSet.stdSimplex.obj k.unop).obj k))
        e').trans ?_
    exact eq_of_heq (app_congr_heq A (Prod.ext rfl
      (SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv b.1)))))
  obtain ⟨L, hL, hLA⟩ := exists_lift_of_rlp φ hφ s₀ A fun z ↦ hA ⟨z.1.2, z.2⟩ z.1.1
  have hLmem : L ∈ (invertingPart p F E).obj (op ⦋m⦌) := mem_sectionPart_iff.2 fun b e he ↦ by
    have h := mem_sectionPart_iff.1 (SSet.yonedaEquiv t).2 b e he
    have hb : A.atParam b = (L.atParam b).push φ :=
      NerveSection.ext (funext fun k ↦ funext fun x ↦ (hLA _).symm)
    change SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((A.atParam b).app e)) at h
    rw [hb] at h
    exact SSet.isEquivalenceEdge_of_rlp (hφ _) (SSet.isEquivalenceEdge_of_edge_eq
      (e := SSet.Edge.mk' _) rfl h)
  refine ⟨⟨⟨SSet.yonedaEquiv.symm (show (invertingPart p F E : SSet.{u}).obj (op ⦋m⦌) from
    ⟨L, hLmem⟩), ?_, ?_⟩⟩⟩
  · refine (cancel_mono (invertingPart p F E).ι).1 ?_
    rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
    exact ι_comp_yonedaEquiv_symm _ L fun x b ↦ hL ⟨(x, b.1), b.2⟩
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
    exact Subtype.ext (NerveSection.ext (funext fun k ↦ funext fun x ↦ hLA x))

/-- A map with levelwise lifts up to invertible homotopy gives a categorical equivalence of
sections inverting `E`. -/
theorem isCategoricalEquivalence_invertingMap (hF : ∀ c, SSet.Quasicategory (F.obj c))
    (hG : ∀ c, SSet.Quasicategory (G.obj c)) (hφ : ∀ c, SSet.HasHomotopyLifts (φ.app c)) :
    SSet.IsCategoricalEquivalence_o (invertingMap (p := p) E φ) := by
  have hs : ∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp ((SSet.pathDiagramStart φ).app c) :=
    fun c ↦ have := hG c; SSet.rlp_pathStart (φ.app c)
  have he : ∀ c, (MorphismProperty.monomorphisms SSet.{u}).rlp ((SSet.pathDiagramEnd φ).app c) :=
    fun c ↦ SSet.rlp_pathEnd (hφ c)
  have hP : ∀ c, SSet.Quasicategory ((SSet.pathDiagram φ).obj c) :=
    fun c ↦ have := hF c; SSet.quasicategory_of_rlp (hs c)
  have : SSet.Quasicategory (invertingPart p F E : SSet.{u}) := quasicategory_sectionPart hF _
  have : SSet.Quasicategory (invertingPart p G E : SSet.{u}) := quasicategory_sectionPart hG _
  have : SSet.Quasicategory (invertingPart p (SSet.pathDiagram φ) E : SSet.{u}) :=
    quasicategory_sectionPart hP _
  have hc : SSet.IsCategoricalEquivalence_o
      (invertingMap (p := p) E (SSet.pathDiagramConst φ)) := by
    refine SSet.IsCategoricalEquivalence_o.of_comp
      (SSet.isCategoricalEquivalence_of_rlp (rlp_invertingMap E _ hs)) ?_
    have e : SSet.pathDiagramConst φ ≫ SSet.pathDiagramStart φ = 𝟙 F := rfl
    rw [← invertingMap_comp, e, invertingMap_id]
    exact ⟨𝟙 _, ⟨SSet.Homotopy.constant _, SSet.Homotopy.isInvertible_constant _⟩,
      SSet.Homotopy.constant _, SSet.Homotopy.isInvertible_constant _⟩
  rw [show invertingMap (p := p) E φ = invertingMap E (SSet.pathDiagramConst φ) ≫
    invertingMap E (SSet.pathDiagramEnd φ) by exact (congrArg (invertingMap (p := p) E) (NatTrans.ext (funext fun c ↦
        (SSet.constPath_pathEnd (φ.app c)).symm))).trans (invertingMap_comp E _ _)]
  exact hc.comp (SSet.isCategoricalEquivalence_of_rlp (rlp_invertingMap E _ he))

/-- A diagram which is levelwise a finite product up to categorical equivalence has, as
quasicategory of sections inverting `E`, the product of those of the factors. -/
theorem isCategoricalEquivalence_lift_invertingMap {ι : Type} [Finite ι] (f : ι → (F ⟶ G))
    (hF : ∀ c, SSet.Quasicategory (F.obj c)) (hG : ∀ c, SSet.Quasicategory (G.obj c))
    (hf : ∀ c, SSet.IsCategoricalEquivalence_o (Pi.lift fun i ↦ (f i).app c)) :
    SSet.IsCategoricalEquivalence_o (Pi.lift fun i ↦ invertingMap (p := p) E (f i)) := by
  let P : I ⥤ SSet.{u} := ∏ᶜ fun _ : ι ↦ G
  let π (i : ι) : P ⟶ G := Pi.π (fun _ : ι ↦ G) i
  let φ : F ⟶ P := Pi.lift f
  have hπ : ∀ k m, Function.Bijective fun (x : (P.obj k).obj m) i ↦ ((π i).app k).app m x :=
    fun k ↦ SSet.bijective_of_isLimit_fan
      (isLimitFanMkObjOfIsLimit ((evaluation _ SSet.{u}).obj k) _ _ (productIsProduct _))
  have hP : ∀ k, SSet.Quasicategory (P.obj k) :=
    fun k ↦ SSet.quasicategory_of_bijective (hπ k) fun _ ↦ hG k
  have hφ : ∀ k, SSet.HasHomotopyLifts (φ.app k) := fun k ↦ by
    have := hF k
    have := hP k
    refine SSet.IsCategoricalEquivalence_o.hasHomotopyLifts ?_
    let e : P.obj k ⟶ ∏ᶜ fun _ : ι ↦ G.obj k := Pi.lift fun i ↦ (π i).app k
    obtain ⟨g, hg⟩ := SSet.exists_hom_of_bijective (hπ k)
      fun i ↦ Pi.π (fun _ : ι ↦ G.obj k) i
    have : IsIso e := ⟨g, SSet.hom_ext_of_bijective (hπ k) fun i ↦ by
      rw [Category.assoc, hg i]
      simp [e], Pi.hom_ext _ _ fun i ↦ by simpa [e] using hg i⟩
    have he : φ.app k ≫ e = Pi.lift fun i ↦ (f i).app k := Pi.hom_ext _ _ fun i ↦ by
      simp [e, ← NatTrans.comp_app, φ, π]
    have := (hf k).comp_isIso (inv e)
    rwa [← he, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at this
  let split : (invertingPart p P E : SSet.{u}) ⟶ ∏ᶜ fun _ : ι ↦ (invertingPart p G E : SSet.{u}) :=
    Pi.lift fun i ↦ invertingMap E (π i)
  have hsplit : IsIso split := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro q
    rw [isIso_iff_bijective]
    have hbij := SSet.bijective_of_isLimit_fan (productIsProduct fun _ : ι ↦
      (invertingPart p G E : SSet.{u})) q
    have hval : ∀ t i, (Pi.π (fun _ : ι ↦ (invertingPart p G E : SSet.{u})) i).app q
        (split.app q t) = (invertingMap E (π i)).app q t := fun t i ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π (fun i ↦ invertingMap E (π i)) i) q) t
    have hs := bijective_push (p := fst T (SSet.stdSimplex.obj q.unop) ≫ p) π hπ
    refine ⟨fun t t' e ↦ Subtype.ext (hs.1 (funext fun i ↦ congrArg Subtype.val
      ((hval t i).symm.trans ((congrArg _ e).trans (hval t' i))))), fun x ↦ ?_⟩
    obtain ⟨s, hs'⟩ := hs.2 fun i ↦
      ((Pi.π (fun _ : ι ↦ (invertingPart p G E : SSet.{u})) i).app q x).1
    refine ⟨⟨s, mem_sectionPart_iff.2 fun b e he ↦ ?_⟩,
      hbij.1 (funext fun i ↦ (hval _ i).trans (Subtype.ext (congrFun hs' i)))⟩
    refine (SSet.isEquivalenceEdge_iff_of_bijective (hπ _) _).2 fun i ↦ ?_
    have := mem_sectionPart_iff.1
      ((Pi.π (fun _ : ι ↦ (invertingPart p G E : SSet.{u})) i).app q x).2 b e he
    rw [← congrFun hs' i] at this
    exact this
  have e : (Pi.lift fun i ↦ invertingMap (p := p) E (f i)) = invertingMap E φ ≫ split :=
    Pi.hom_ext _ _ fun i ↦ by simp [split, ← invertingMap_comp, φ, π]
  rw [e]
  exact (isCategoricalEquivalence_invertingMap E φ hF hP hφ).comp_isIso split

end Canon.NerveSection
