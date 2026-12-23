/-
Loops at the second arrow of a unit witness, acting on the endomorphisms of the first.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CentreAssembly.BoundaryTriple

/-!
# The action of loops at the target is whiskering

For an arrow `f` with a contraction of its target the loops at the second arrow of the resulting
witness are equivalent to the loops at the identity of the target, and acting by the image of a
loop on the unit is whiskering it by `f`.

* `HigherFusion.isEquivalence_sectR_snd`: the restriction to a fibre of an equivalence over a
  category.
* `HigherFusion.exists_fibreLift`: pairs of arrows along a span lift to a space weakly equivalent
  to its apex, with the same composites.
* `HigherFusion.realizeIdIso`: the comparison of the identity.
* `HigherFusion.exists_targetLoops`: the equivalence and the action.
-/

universe v w v' w'

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Fibre

variable {A P Q : Type*} [Category A] [Category P] [Category Q] (G : A × P ⥤ A × Q)
  [G.IsEquivalence] (i : G ⋙ CategoryTheory.Prod.fst A Q ≅ CategoryTheory.Prod.fst A P)

include i in
/-- An equivalence over a category restricts to equivalences of the fibres. -/
theorem isEquivalence_sectR_snd (k : A) :
    (Prod.sectR k P ⋙ G ⋙ CategoryTheory.Prod.snd A Q).IsEquivalence where
  faithful := ⟨fun {b b'} φ φ' e => by
    have n₁ := i.hom.naturality (Prod.mkHom (𝟙 k) φ)
    have n₂ := i.hom.naturality (Prod.mkHom (𝟙 k) φ')
    have e' : G.map (Prod.mkHom (𝟙 k) φ) = G.map (Prod.mkHom (𝟙 k) φ') :=
      Prod.ext ((cancel_mono (i.hom.app (k, b'))).1 (n₁.trans n₂.symm)) e
    exact congrArg Prod.snd (G.map_injective e')⟩
  full := ⟨fun {b b'} ψ => by
    let T : G.obj (k, b) ⟶ G.obj (k, b') :=
      Prod.mkHom (i.hom.app (k, b) ≫ i.inv.app (k, b')) ψ
    have n := i.hom.naturality (G.preimage T)
    have h₁ : (G.preimage T).1 = 𝟙 k := by
      refine (cancel_epi (i.hom.app (k, b))).1 (n.symm.trans ?_)
      change (G.map (G.preimage T)).1 ≫ i.hom.app (k, b') = _
      rw [G.map_preimage]
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (i.inv_hom_id_app (k, b')))
    refine ⟨(G.preimage T).2, ?_⟩
    have e : Prod.mkHom (𝟙 k) (G.preimage T).2 = G.preimage T := Prod.ext h₁.symm rfl
    exact (congrArg (fun z => (G.map z).2) e).trans (congrArg Prod.snd (G.map_preimage T))⟩
  essSurj := ⟨fun c => by
    let p := G.objPreimage (k, c)
    let j : p.1 ≅ k := (i.app p).symm ≪≫
      (CategoryTheory.Prod.fst A Q).mapIso (G.objObjPreimageIso (k, c))
    exact ⟨p.2, ⟨(CategoryTheory.Prod.snd A Q).mapIso
      (G.mapIso (j.symm.prod (Iso.refl p.2)) ≪≫ G.objObjPreimageIso (k, c))⟩⟩⟩

end Fibre

section Lift

variable {m : ℕ} {P A B B' D : NUpleSimplicialSpace.{0} (m + 1 + 1)} {α : P ⟶ A} {β : P ⟶ B}
  {γ : P ⟶ D} {a : A.Obj} {b : B.Obj} {d : D.Obj}

/-- Pairs of arrows along a span lift to a space weakly equivalent to its apex: fixing the first
arrow gives an equivalence onto the second arrows there, composing as along the span. -/
theorem exists_fibreLift (hs : IsPairSpan α β) (σ : SpanPoint α β γ a b d)
    {W' : NUpleSimplicialSpace.{0} (m + 1 + 1)}
    {π : W' ⟶ P} (hW : IsNFoldSegal W') (hπ : ∀ K, IsWeakEquivalence (π.app K)) {e : W'.Obj}
    (he : objMap π e = σ.pt) {w₁ : W' ⟶ A} (h₁ : objMap w₁ e = a) (e₁ : π ≫ α = w₁)
    {w₀ : W' ⟶ D} (h₀ : objMap w₀ e = d) (e₀ : π ≫ γ = w₀) {w₂ : W' ⟶ B'} {c : B'.Obj}
    (h₂ : objMap w₂ e = c) (hw : IsPairSpan w₁ w₂) (k : hoCat (A.homSpace a a)) :
    ∃ Λ : hoCat (B.homSpace b b) ⥤ hoCat (W'.homSpace e e),
      (Λ ⋙ pushArrow w₂ h₂).IsEquivalence ∧
        Nonempty (Λ ⋙ pushArrow w₁ h₁ ≅ (Functor.const _).obj k) ∧
        Nonempty (Λ ⋙ pushArrow w₀ h₀ ≅ Prod.sectR k _ ⋙ arrowComp hs σ σ) := by
  let P₁ := hoCat.map (homSpaceMapOfEq α σ.fst_eq σ.fst_eq)
  let P₂ := hoCat.map (homSpaceMapOfEq β σ.snd_eq σ.snd_eq)
  have : (P₁.prod' P₂).IsEquivalence :=
    (isPairSpan_homSpaceMapOfEq hs σ.fst_eq σ.fst_eq σ.snd_eq σ.snd_eq).isEquivalence
  let Q := pushArrow π he
  have : Q.IsEquivalence :=
    isEquivalence_pushArrow π hW (isCompleteNFoldSegal_apex hs) hπ e he
  have : ((pushArrow w₁ h₁).prod' (pushArrow w₂ h₂)).IsEquivalence :=
    isEquivalence_pushArrows hw e _ _
  let cQ : Q.inv ⋙ Q ≅ 𝟭 _ := Q.asEquivalence.counitIso
  let M := (P₁.prod' P₂).inv ⋙ Q.inv
  let i₁ : M ⋙ pushArrow w₁ h₁ ≅ CategoryTheory.Prod.fst _ _ :=
    Functor.isoWhiskerLeft M
        (eqToIso (pushArrow_comp π he α σ.fst_eq w₁ h₁ e₁).symm) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight cQ P₁ ≪≫ Functor.leftUnitor P₁) ≪≫
      Functor.isoWhiskerLeft (P₁.prod' P₂).inv
        (NatIso.ofComponents (fun _ => Iso.refl _)
          (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) :
          P₁ ≅ P₁.prod' P₂ ⋙ CategoryTheory.Prod.fst _ _) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (P₁.prod' P₂).asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _
  refine ⟨Prod.sectR k _ ⋙ M, ?_, ⟨?_⟩, ⟨?_⟩⟩
  · let G := M ⋙ (pushArrow w₁ h₁).prod' (pushArrow w₂ h₂)
    have := isEquivalence_sectR_snd G (NatIso.ofComponents (fun z => i₁.app z)
      fun φ => i₁.hom.naturality φ) k
    exact Functor.isEquivalence_of_iso (F := Prod.sectR k _ ⋙ G ⋙ CategoryTheory.Prod.snd _ _)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  · exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i₁ ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm
  · exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft M
        (eqToIso (pushArrow_comp π he γ σ.third_eq w₀ h₀ e₀).symm) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight cQ _ ≪≫ Functor.leftUnitor _))

end Lift

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} {u x : X.Obj}
  {f : (X.homSpace u x).Obj} {Φ : Type w'} [Category.{v'} Φ] [MonoidalCategory Φ]
  (EC : EndComparisons (X.homSpace u x) f Φ) {B : Type w} [Category.{v} B] [MonoidalCategory B]
  [BraidedCategory B] (LC : GridComparisons X x B) (h : (ArrowOver u x).Obj)
  (hh : objMap (arrowOverFst u x) h = f) (hX : IsCompleteNFoldSegal X)

/-- The second arrow of the witness of an arrow with contracted target. -/
abbrev targetArrow : (X.homSpace x x).Obj :=
  objMap (X.compSecond u x x) (objMap (hoPullbackFunctor.fst _ _) (objMap (overWitness u x) h))

/-- The comparison takes the identity to the unit. -/
def realizeIdIso : EC.realize.obj (hoCat.mk ((X.homSpace u x).idHom f)) ≅ 𝟙_ Φ :=
  eqToIso (congrArg (fun z => EC.realize.obj (hoCat.mk z))
      (objMap_chainEdge_idChain f (SimplexCategory.σ (0 : Fin 1))).symm) ≪≫
    (EC.unitIso.app (hoCat.mk (idChain (X.homSpace u x) f ⦋0⦌))).symm

set_option maxHeartbeats 800000 in
/-- **Acting on the unit is whiskering**: some equivalence from the loops at the second arrow of
the witness to the loops at the identity turns whiskering by `f` into the action on the unit. -/
theorem exists_targetLoops :
    ∃ R : hoCat ((X.homSpace x x).homSpace (targetArrow h) (targetArrow h)) ⥤ B, R.IsEquivalence ∧
      Nonempty (R ⋙ ((Functor.const B).obj (𝟙_ Φ)).prod' (𝟭 B) ⋙ loopAction EC LC h hh hX ≅
        (arrowSpan hX u x x).whiskerFst (witnessTargetPoint hX h hh) (witnessTargetPoint hX h hh)
            (hoCat.mk ((X.homSpace u x).idHom f)) ⋙ EC.realize) := by
  let σ := witnessTargetPoint hX h hh
  obtain ⟨Λ, hΛ, ⟨i₁⟩, ⟨i₀⟩⟩ := exists_fibreLift (arrowSpan hX u x x).isPairSpan σ
    (isCompleteNFoldSegal_witness u x hX).1
    (isWeakEquivalence_fst_id (X.compSecond u x x)
      (isCompleteNFoldSegal_apex (arrowSpan hX u x x).isPairSpan).1.kanComplex_level
      (isCompleteNFoldSegal_homSpace hX x x).1.kanComplex_level)
    (e := objMap (overWitness u x) h) rfl (objMap_witnessFirst_base h hh) rfl
    (objMap_witnessComposite_base h hh) rfl (objMap_witnessSecond_base h)
    (isPairSpan_witness u x hX) (hoCat.mk ((X.homSpace u x).idHom f))
  have : LC.toEndComparisons.realize.IsEquivalence := LC.isEquivalence
  let R := (Λ ⋙ pushArrow (witnessSecond u x) (objMap_witnessSecond_base h)) ⋙
    LC.toEndComparisons.realize
  refine ⟨R, inferInstance, ?_⟩
  obtain ⟨α, -⟩ := isReadingFactor_loopAction EC LC h hh hX
  -- the first values are the unit
  let one := realizeIdIso EC
  let j : Λ ⋙ pushArrow (witnessFirst u x) (objMap_witnessFirst_base h hh) ⋙ EC.realize ≅
      (Functor.const _).obj (𝟙_ Φ) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i₁ _ ≪≫
      NatIso.ofComponents (fun _ => one) fun φ =>
        (congrArg (· ≫ one.hom) (EC.realize.map_id _)).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)
  let s : R ⋙ ((Functor.const B).obj (𝟙_ Φ)).prod' (𝟭 B) ≅
      Λ ⋙ (sourceReading EC LC h hh).realize :=
    NatIso.ofComponents (fun β => (j.app β).symm.prod (Iso.refl (R.obj β)))
      fun φ => Prod.ext (j.inv.naturality φ)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Λ α ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i₀ EC.realize⟩

end HigherFusion

end
