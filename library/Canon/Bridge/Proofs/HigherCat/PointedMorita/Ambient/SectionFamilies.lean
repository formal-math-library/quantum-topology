import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.GridOver
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.PackUnpack
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyKan
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.VerticalExtension

/-!
# Families of sections of diagrams of sections

A family over `K` of sections of the diagram of sections over `X` of the values of `F` is the same
as a family over `K × X` of sections of `F` uncurried.  So pushing such families along the
restriction to a part of `X` is a Kan fibration when the property is invariant along invertible
families.

## Main definitions

* `Canon.NerveSection.sectionRestrict`
* `Canon.NerveSection.pushFamily`, `Canon.NerveSection.unpackFamily`

## Main results

* `Canon.NerveSection.fibration_pushFamily_sectionRestrict`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I J : Type} [SmallCategory I] [SmallCategory J] {X X' K : SSet.{0}}

/-- The map of spaces of families of a map of diagrams carrying one property to the other. -/
def pushFamily {q : K ⟶ nerve J} {G G' : J ⥤ SSet.{u}} (α : G ⟶ G')
    {P : NerveSection q G → Prop} {P' : NerveSection q G' → Prop}
    (hP : ∀ s, P s → P' (s.push α)) : familySpace q G P ⟶ familySpace q G' P' where
  app _ := ↾fun t ↦ ⟨t.1.push α, fun b ↦ hP _ (t.2.1 b),
    fun e he ↦ SSet.isEquivalenceEdge_mk'_app (t.2.2 e he) _⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

variable {p : X ⟶ nerve I} {q : K ⟶ nerve J} {E : Set (X _⦋1⦌)} {E' : Set (X' _⦋1⦌)}
  {F : J ⥤ I ⥤ SSet.{u}}

variable (p F) in
/-- Restriction of the diagram of sections along a map carrying the inverted edges to inverted
ones. -/
def sectionRestrict (φ : X' ⟶ X) (hφ : ∀ e ∈ E', φ.app _ e ∈ E) :
    sectionDiagram p E F ⟶ sectionDiagram (φ ≫ p) E' F where
  app _ := invertingRestrict φ hφ
  naturality _ _ f := invertingMap_invertingRestrict φ hφ (F.map f)

variable (P : NerveSection q (sectionDiagram p E F) → Prop)

/-- The property of a section over pairs of simplices to be unpacked from one with the property
`P`. -/
def IsPacked (u : NerveSection (pairMap q p) (Functor.uncurry.obj F)) : Prop :=
  ∃ h : InvertsAtVertices E u, P (pack u h)

/-- The parameters exchanged with the simplices of `X`. -/
def exchangeParam (K X B : SSet.{0}) : (K ⊗ X) ⊗ B ⟶ (K ⊗ B) ⊗ X :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- The simplices of `X` exchanged with the parameters. -/
def exchangeBase (K X B : SSet.{0}) : (K ⊗ B) ⊗ X ⟶ (K ⊗ X) ⊗ B :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- The unpacked family of a family of sections of the diagram of sections. -/
def unpackFamily (hF : ∀ j i, SSet.Quasicategory ((F.obj j).obj i)) :
    familySpace q (sectionDiagram p E F) P ⟶
      familySpace (pairMap q p) (Functor.uncurry.obj F) (IsPacked P) where
  app m := ↾fun t ↦ ⟨(t.1.unpack.pullback (exchangeParam K X (SSet.stdSimplex.obj m.unop)) :),
    fun b ↦ ⟨InvertsAtVertices.unpack (t.1.atParam b),
      (congrArg P (pack_unpack (t.1.atParam b))).mpr (t.2.1 b)⟩,
    fun e he ↦ by
      obtain ⟨⟨k, x⟩, b⟩ := e
      obtain ⟨⟨a, v⟩, ha⟩ := he
      obtain rfl : k = _ := congrArg Prod.fst ha
      obtain rfl : x = _ := congrArg Prod.snd ha
      exact isEquivalenceEdge_unpack hF t.1
        ((_, b) : (K ⊗ SSet.stdSimplex.obj m.unop) _⦋1⦌) (t.2.2 _ ⟨a, rfl⟩) v⟩
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- Families over the product are the unpacked families. -/
theorem isIso_unpackFamily (hF : ∀ j i, SSet.Quasicategory ((F.obj j).obj i)) :
    IsIso (unpackFamily (q := q) P hF) := by
  have : ∀ m, IsIso ((unpackFamily (q := q) P hF).app m) := fun m ↦ by
    refine (isIso_iff_bijective _).2 ⟨fun t t' h ↦ Subtype.ext (unpack_injective ?_), fun T ↦ ?_⟩
    · exact congrArg (fun T : NerveSection _ _ ↦
        T.pullback (exchangeBase K X (SSet.stdSimplex.obj m.unop))) (congrArg Subtype.val h)
    · let B := SSet.stdSimplex.{0}.obj m.unop
      let U : NerveSection (pairMap (fst K B ≫ q) p) (Functor.uncurry.obj F) :=
        (T.1.pullback (exchangeBase K X B) :)
      have hU : InvertsAtVertices E U := fun ⟨a, b⟩ e he ↦ (T.2.1 b).1 a e he
      refine ⟨⟨pack U hU, fun b ↦ ?_, fun e he ↦ ?_⟩, Subtype.ext ?_⟩
      · obtain ⟨h, hP⟩ := T.2.1 b
        refine (congrArg P (unpack_injective ?_)).mpr hP
        exact (congrArg (fun V : NerveSection _ _ ↦
          V.pullback (lift (𝟙 K) (SSet.const b) ▷ X)) (unpack_pack U hU)).trans
            (unpack_pack (T.1.atParam b) h).symm
      · obtain ⟨a, ha⟩ := he
        exact isEquivalenceEdge_pack hF U hU e fun v ↦
          T.2.2 _ ⟨(a, v), Prod.ext ha rfl⟩
      · exact congrArg (fun V : NerveSection _ _ ↦ V.pullback (exchangeParam K X B))
          (unpack_pack U hU)
  exact NatIso.isIso_of_isIso_app _

variable {P}

/-- Inverting at the vertices of `K` is invariant along invertible families. -/
theorem InvertsAtVertices.of_family (hF : ∀ j i, SSet.Quasicategory ((F.obj j).obj i))
    (t : NerveSection (fst (K ⊗ X) (Δ[1] : SSet.{0}) ≫ pairMap q p) (Functor.uncurry.obj F))
    (ht : ∀ e : ((K ⊗ X) ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ a, e.1 = (K ⊗ X).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)))
    (r r' : (Δ[1] : SSet.{0}) _⦋0⦌) (hr : InvertsAtVertices E (t.atParam r)) :
    InvertsAtVertices E (t.atParam r') := by
  intro v e he
  let ω : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  have hω : ∀ i, (Δ[1] : SSet.{0}).δ i ω = SSet.stdSimplex.obj₀Equiv.symm (![1, 0] i) := fun i ↦
    SSet.stdSimplex.objEquiv.injective (by ext j; fin_cases i <;> fin_cases j <;> rfl)
  have hσ : ∀ {Y : SSet.{0}} (y : Y _⦋0⦌),
      Y.σ 0 y = Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op y := fun {Y} y ↦
    congrArg (fun g ↦ (ConcreteCategory.hom (Y.map (Quiver.Hom.op g))) y)
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
  let ε : (K ⊗ X) _⦋1⦌ := (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v, e)
  have hiff := isEquivalenceEdge_atParam_iff (t := t) (e := ε) (b := ω)
    (fun c ↦ hF c.1 c.2) fun x ↦ ht ((K ⊗ X).σ 0 x, ω) ⟨x, hσ x⟩
  have key : ∀ a : Fin 2, InvertsPair t ε ((Δ[1] : SSet.{0}).σ 0
      (SSet.stdSimplex.obj₀Equiv.symm a)) ↔
        InvertsPair t ε ((Δ[1] : SSet.{0}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0)) := fun a ↦ by
    fin_cases a
    · rfl
    · exact hω 1 ▸ hω 0 ▸ hiff.symm
  obtain ⟨r, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective r
  obtain ⟨r', rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective r'
  exact InvertsPair.congr rfl (hσ _)
    ((key r').2 ((key r).1 (InvertsPair.congr rfl (hσ _).symm (hr v e he))))

/-- Being unpacked from a section with a property invariant along invertible families is
invariant along invertible families. -/
theorem IsPacked.invariant (hF : ∀ j i, SSet.Quasicategory ((F.obj j).obj i))
    (hinv : ∀ t : NerveSection (fst K (Δ[1] : SSet.{0}) ≫ q) (sectionDiagram p E F),
      (∀ e : (K ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
        (∃ a, e.1 = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e))) →
      ∀ a b : (Δ[1] : SSet.{0}) _⦋0⦌, P (t.atParam a) → P (t.atParam b))
    (t : NerveSection (fst (K ⊗ X) (Δ[1] : SSet.{0}) ≫ pairMap q p) (Functor.uncurry.obj F))
    (ht : ∀ e : ((K ⊗ X) ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
      (∃ a, e.1 = (K ⊗ X).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e)))
    (r r' : (Δ[1] : SSet.{0}) _⦋0⦌) (hr : IsPacked P (t.atParam r)) :
    IsPacked P (t.atParam r') := by
  let B : SSet.{0} := Δ[1]
  let U : NerveSection (pairMap (fst K B ≫ q) p) (Functor.uncurry.obj F) :=
    (t.pullback (exchangeBase K X B) :)
  have hall : ∀ b, InvertsAtVertices E (t.atParam b) := fun b ↦
    InvertsAtVertices.of_family hF t ht r b hr.1
  have hU : InvertsAtVertices E U := fun ⟨a, b⟩ e he ↦ hall b a e he
  have hat : ∀ b, (pack U hU).atParam b = pack (t.atParam b) (hall b) := fun b ↦
    unpack_injective ((congrArg (fun V : NerveSection _ _ ↦
      V.pullback (lift (𝟙 K) (SSet.const b) ▷ X)) (unpack_pack U hU)).trans
        (unpack_pack (t.atParam b) (hall b)).symm)
  refine ⟨hall r', ?_⟩
  rw [← hat]
  refine hinv (pack U hU) (fun e he ↦ ?_) r r' ?_
  · obtain ⟨a, ha⟩ := he
    exact isEquivalenceEdge_pack hF U hU e fun v ↦ ht _ ⟨(a, v), Prod.ext ha rfl⟩
  · rw [hat]
    exact hr.2

/-- Pushing families of sections of the diagram of sections along the restriction to a part of
the base is a Kan fibration, when the property is invariant along invertible families. -/
theorem fibration_pushFamily_sectionRestrict (hF : ∀ j i, SSet.Quasicategory ((F.obj j).obj i))
    (φ : X' ⟶ X) [Mono φ] (hφ : ∀ e ∈ E', φ.app _ e ∈ E)
    {P' : NerveSection q (sectionDiagram (φ ≫ p) E' F) → Prop}
    (hP : ∀ s, P s → P' (s.push (sectionRestrict p F φ hφ)))
    (hinv : ∀ t : NerveSection (fst K (Δ[1] : SSet.{0}) ≫ q) (sectionDiagram p E F),
      (∀ e : (K ⊗ (Δ[1] : SSet.{0})) _⦋1⦌,
        (∃ a, e.1 = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a) →
          SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app e))) →
      ∀ a b : (Δ[1] : SSet.{0}) _⦋0⦌, P (t.atParam a) → P (t.atParam b)) :
    Fibration (pushFamily (sectionRestrict p F φ hφ) hP) := by
  have hP₀ : ∀ u, IsPacked P u → IsPacked P' (u.pullback (K ◁ φ)) := fun u ⟨h, hu⟩ ↦ by
    refine ⟨fun v e he ↦ h v _ (hφ e he), (congrArg P' (unpack_injective ?_)).mpr (hP _ hu)⟩
    exact (unpack_pack _ _).trans
      (congrArg (fun V : NerveSection _ _ ↦ V.pullback (K ◁ φ)) (unpack_pack u h).symm)
  have hi := isIso_unpackFamily (q := q) P hF
  have hi' := isIso_unpackFamily (q := q) P' hF
  have : Mono (K ◁ φ) := ⟨fun {Z} a b h ↦ CartesianMonoidalCategory.hom_ext _ _
    (by simpa using congrArg (· ≫ fst _ _) h)
    ((cancel_mono φ).1 (by simpa using congrArg (· ≫ snd _ _) h))⟩
  have hfib : Fibration (familyMap (K ◁ φ) hP₀) :=
    fibration_familyMap (fun c ↦ hF c.1 c.2) hP₀ fun t ht _ ↦ IsPacked.invariant hF hinv t ht
  have e : pushFamily (sectionRestrict p F φ hφ) hP ≫ unpackFamily (q := q) P' hF =
      unpackFamily (q := q) P hF ≫ familyMap (K ◁ φ) hP₀ :=
    SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  rw [fibration_iff] at hfib ⊢
  exact ((fibrations SSet.{u}).arrow_mk_iso_iff
    (Arrow.isoMk (@asIso _ _ _ _ _ hi) (@asIso _ _ _ _ _ hi') e.symm)).2 hfib

end Canon.NerveSection
