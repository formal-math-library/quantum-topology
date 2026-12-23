import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityConjugate

/-!
# Assembling the adjunctions of the six operations

Categories with dualities stand for `Hol` of three schemes. A map factors as `p ∘ g`, where `g`
has a direct image left adjoint to its extraordinary inverse image and commuting with dualities,
and `p` has a shifted inverse image `p^*` left adjoint to its direct image with `D p^! D ≅ p^*`.
If inverse and direct images compose, then `D f^! D ⊣ f_*` and `D f_* D ⊣ f^!`, and conversely
these adjunctions make direct images compose as soon as inverse images do.

## Main results

* `CategoryTheory.Adjunction.nonempty_conjugate_adjunctions_of_factorisation`
* `CategoryTheory.Adjunction.nonempty_iso_of_conjugate_adjunctions`
-/

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u₃}
  [Category.{v₃} C]

/-- A contravariant endofunctor with square isomorphic to the identity commutes past a functor
that it conjugates. -/
def Functor.conjugateIso {DA : Aᵒᵖ ⥤ A} {DB : Bᵒᵖ ⥤ B} (eA : 𝟭 A ≅ DA.rightOp ⋙ DA)
    {F : A ⥤ B} (h : DA ⋙ F ≅ F.op ⋙ DB) : DA.rightOp ⋙ F.op ⋙ DB ≅ F :=
  Functor.isoWhiskerLeft DA.rightOp h.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight eA.symm F ≪≫ Functor.leftUnitor F

/-- Conjugating twice by dualities gives the functor back. -/
def Functor.doubleConjugateIso {DA : Aᵒᵖ ⥤ A} {DB : Bᵒᵖ ⥤ B} (eA : 𝟭 A ≅ DA.rightOp ⋙ DA)
    (eB : 𝟭 B ≅ DB.rightOp ⋙ DB) (F : A ⥤ B) :
    DA.rightOp ⋙ (DA.rightOp ⋙ F.op ⋙ DB).op ⋙ DB ≅ F :=
  NatIso.ofComponents (fun X => (eB.app _).symm ≪≫ F.mapIso (eA.app X).symm) fun {X Y} f => by
    have h₁ := eB.inv.naturality (F.map (DA.map (DA.map f.op).op))
    have h₂ := congr(F.map $(eA.inv.naturality f))
    dsimp at h₁ h₂ ⊢
    rw [Category.assoc, reassoc_of% h₁, ← F.map_comp, h₂, F.map_comp]

/-- The conjugate of a composite is the composite of the conjugates. -/
def Functor.conjugateCompIso {DA : Aᵒᵖ ⥤ A} {DB : Bᵒᵖ ⥤ B} {DC : Cᵒᵖ ⥤ C}
    (eB : 𝟭 B ≅ DB.rightOp ⋙ DB) (F : A ⥤ B) (G : B ⥤ C) :
    (DA.rightOp ⋙ F.op ⋙ DB) ⋙ DB.rightOp ⋙ G.op ⋙ DC ≅ DA.rightOp ⋙ (F ⋙ G).op ⋙ DC :=
  Functor.isoWhiskerLeft DA.rightOp
    (Functor.isoWhiskerLeft F.op
      ((Functor.associator DB DB.rightOp (G.op ⋙ DC)).symm ≪≫
        Functor.isoWhiskerRight (NatIso.ofComponents (fun X => (eB.app X.unop).op) fun f =>
          Quiver.Hom.unop_inj <| by simpa using (eB.hom.naturality f.unop).symm :
            DB ⋙ DB.rightOp ≅ 𝟭 Bᵒᵖ) (G.op ⋙ DC) ≪≫ Functor.leftUnitor _))

namespace Adjunction

variable {DA : Aᵒᵖ ⥤ A} {DB : Bᵒᵖ ⥤ B} {DC : Cᵒᵖ ⥤ C}
  (eA : 𝟭 A ≅ DA.rightOp ⋙ DA) (eB : 𝟭 B ≅ DB.rightOp ⋙ DB) (eC : 𝟭 C ≅ DC.rightOp ⋙ DC)

include eA eB eC

/-- The adjunctions of a map that factors: from `g_* ⊣ g^!`, `p^* ⊣ p_*`, `D g_* ≅ g_* D` and
`D p^! D ≅ p^*` to `D f^! D ⊣ f_*` and `D f_* D ⊣ f^!`. -/
theorem nonempty_conjugate_adjunctions_of_factorisation
    {gDir : A ⥤ B} {gUp : B ⥤ A} (adjg : gDir ⊣ gUp) (hg : DA ⋙ gDir ≅ gDir.op ⋙ DB)
    {pDir : B ⥤ C} {pUp pStar : C ⥤ B} (adjp : pStar ⊣ pDir)
    (hp : DC.rightOp ⋙ pUp.op ⋙ DB ≅ pStar)
    {fDir : A ⥤ C} {fUp : C ⥤ A} (hDir : gDir ⋙ pDir ≅ fDir) (hUp : pUp ⋙ gUp ≅ fUp) :
    Nonempty (DC.rightOp ⋙ fUp.op ⋙ DA ⊣ fDir) ∧
      Nonempty (DA.rightOp ⋙ fDir.op ⋙ DC ⊣ fUp) := by
  let gAdj : DB.rightOp ⋙ gUp.op ⋙ DA ⊣ gDir :=
    (adjg.conjugateByDuality DA DB eA eB).ofNatIsoRight (Functor.conjugateIso eA hg)
  let fAdj : DC.rightOp ⋙ fUp.op ⋙ DA ⊣ fDir :=
    (((adjp.ofNatIsoLeft hp.symm).comp gAdj).ofNatIsoLeft
      (Functor.conjugateCompIso eB pUp gUp ≪≫
        Functor.isoWhiskerLeft DC.rightOp
          (Functor.isoWhiskerRight (NatIso.op hUp.symm) DA))).ofNatIsoRight hDir
  exact ⟨⟨fAdj⟩, ⟨(fAdj.conjugateByDuality DC DA eC eA).ofNatIsoRight
    (Functor.doubleConjugateIso eC eA fUp)⟩⟩

omit eA eC in
/-- If `D u^! D ⊣ u_*` for `u = f, g` and their composite `h`, and `g^!` then `f^!` is `h^!`, then
`f_*` then `g_*` is `h_*`. -/
theorem nonempty_iso_of_conjugate_adjunctions {fDir : A ⥤ B} {fUp : B ⥤ A} {gDir : B ⥤ C}
    {gUp : C ⥤ B} {hDir : A ⥤ C} {hUp : C ⥤ A}
    (adjf : DB.rightOp ⋙ fUp.op ⋙ DA ⊣ fDir) (adjg : DC.rightOp ⋙ gUp.op ⋙ DB ⊣ gDir)
    (adjh : DC.rightOp ⋙ hUp.op ⋙ DA ⊣ hDir) (e : gUp ⋙ fUp ≅ hUp) :
    Nonempty (fDir ⋙ gDir ≅ hDir) :=
  ⟨((adjg.comp adjf).ofNatIsoLeft (Functor.conjugateCompIso eB gUp fUp ≪≫
    Functor.isoWhiskerLeft DC.rightOp
      (Functor.isoWhiskerRight (NatIso.op e.symm) DA))).rightAdjointUniq adjh⟩

end Adjunction

end CategoryTheory
