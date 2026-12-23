/-
Endomorphisms of the second object of a pairing and endomorphisms of its arrow.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.LevelTheory
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.WhiskerSpan
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.SegalPair

/-!
# Whiskering with a universal arrow

Let `a` be an arrow from the fold of an object over `⟨2⟩` to a unit that is universal among
objects and arrows. Then the endomorphisms of the second part are the arrows between the same
ends: an endomorphism is whiskered with the identity of the first part and composed with `a`.
This holds for the whole spaces of arrows, so for their homotopy categories.

* `HigherFusion.PairingSpan.existsUnique_family`: families, one level at a time.
* `HigherFusion.PairingSpan.whiskerApex`, `whiskerTarget`, `whiskerComposite`: the span.
* `HigherFusion.PairingSpan.isEquivalence_whiskerTarget`, `isEquivalence_whiskerComposite`: its
  two legs are equivalences of homotopy categories.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open HigherFusion.LevelClasses HigherFusion.LevelTheory
open CobordismLow (IsDualizable)
open CobordismLow.DimensionOne (IsUniversalArrow)

noncomputable section

namespace HigherFusion.PairingSpan

/-- Families of pairs with given components exist. -/
theorem exists_π₀_ihom_pair {A B Y : SSet.{0}} {L : SSet.{0}} [SSet.KanComplex Y]
    [SSet.KanComplex A] [SSet.KanComplex B] {f : Y ⟶ A} {g : Y ⟶ B}
    (h : IsWeakEquivalence (lift f g)) (a : SSet.π₀ ((ihom L).obj A))
    (b : SSet.π₀ ((ihom L).obj B)) :
    ∃ y, SSet.mapπ₀ ((ihom L).map f) y = a ∧ SSet.mapπ₀ ((ihom L).map g) y = b := by
  obtain ⟨u, rfl⟩ := a.mk_surjective
  obtain ⟨v, rfl⟩ := b.mk_surjective
  have : SSet.KanComplex (A ⊗ B) := kanComplex_tensor A B
  have hb := ((Bridge.isWeakEquivalence_iff _).1 (CobordismLow.Local.isWeakEquivalence_ihom_map L
    ((Bridge.isWeakEquivalence_iff _).2 h))).bijective_mapπ₀
  let e := inv (pairFamilies (L := L) A B)
  let uv : ((ihom L).obj A ⊗ (ihom L).obj B) _⦋0⦌ := (u, v)
  obtain ⟨y, hy⟩ := hb.2 (SSet.π₀.mk (e.app (op ⦋0⦌) uv))
  have k : (pairFamilies (L := L) A B).app (op ⦋0⦌) (e.app (op ⦋0⦌) uv) = uv :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id (pairFamilies A B))
      (op ⦋0⦌)) uv
  refine ⟨y, ?_, ?_⟩
  · rw [← lift_fst f g, Functor.map_comp, SSet.mapπ₀_comp_apply, hy, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (congrArg Prod.fst k)
  · rw [← lift_snd f g, Functor.map_comp, SSet.mapπ₀_comp_apply, hy, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (congrArg Prod.snd k)

/-- The class of a constant family is that of the family. -/
theorem constClass_eq {Z : SSet.{0}} (L : SSet.{0}) (z : Z _⦋0⦌) :
    constClass L z = SSet.π₀.mk ((Canon.constantFamilyMaps L Z).app (op ⦋0⦌) z) :=
  SSet.mapπ₀_mk _ _

section Conjugation

variable {E : Type*} [Category E] {X Y Z : E}

/-- A conjugate of an endomorphism is the identity exactly when it is. -/
theorem conj_eq_id_iff (e : X = Y) (g : X ⟶ X) :
    eqToHom e.symm ≫ g ≫ eqToHom e = 𝟙 Y ↔ g = 𝟙 X := by
  subst e
  simp

/-- An endomorphism followed by an arrow out of a renamed object. -/
theorem conj_comp_eq_iff (e : X = Y) (g : X ⟶ X) (h k : Y ⟶ Z) :
    g ≫ eqToHom e ≫ h = eqToHom e ≫ k ↔ (eqToHom e.symm ≫ g ≫ eqToHom e) ≫ h = k := by
  subst e
  simp

end Conjugation

/-- Weak equivalences between complete spaces give equivalences of homotopy categories. -/
theorem isEquivalence_hoCatMap {n : ℕ} {W V : NUpleSimplicialSpace.{0} (n + 1)}
    (hW : IsNFoldSegal W) (hV : IsCompleteNFoldSegal V) (f : W ⟶ V)
    (hf : ∀ K, IsWeakEquivalence (f.app K)) : (hoCat.map f).IsEquivalence := by
  let pt : NUpleSimplicialSpace.{0} (n + 1) :=
    (Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{0})
  have hpt : IsCompleteNFoldSegal pt :=
    ⟨isNFoldSegal_const_point, fun _ => kanComplex_stdSimplex_zero, satisfiesCSS_const_point⟩
  have hT : ∀ K, Nonempty (Limits.IsTerminal (pt.obj K)) :=
    fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩
  have h := IsPairSpan.isEquivalence (α := f) (β := HigherCat.toPoint W) ⟨hW, hV, hpt, fun K => by
    have hi : IsIso (lift (𝟙 (V.obj K)) (SSet.stdSimplex.isTerminalObj₀.from (V.obj K))) :=
      ⟨fst _ _, lift_fst _ _, by
        ext : 1
        · simp
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    have e : (lift f (HigherCat.toPoint W)).app K =
        f.app K ≫ lift (𝟙 (V.obj K)) (SSet.stdSimplex.isTerminalObj₀.from (V.obj K)) := by
      rw [comp_lift, Category.comp_id]
      exact congrArg (lift (f.app K)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    exact e ▸ (hf K).comp (@isWeakEquivalence_of_isIso _ _ _ hi)⟩
  let G := (hoCat.map f).prod' (hoCat.map (HigherCat.toPoint W))
  have : Subsingleton (hoCat pt) := hoCat.subsingleton_of_isTerminal _ hT
  have hs := hoCat.subsingleton_hom_of_isTerminal pt hT
  exact
    { faithful := ⟨fun {p q} u v e => G.map_injective (Prod.ext e ((hs _ _).elim _ _))⟩
      full := ⟨fun {p q} u => ⟨G.preimage (X := p) (Y := q)
        (Prod.mkHom u (eqToHom (Subsingleton.elim _ _))),
          congrArg Prod.fst (G.map_preimage _)⟩⟩
      essSurj := ⟨fun q => by
        let l : pt.Obj := SSet.stdSimplex.obj₀Equiv.symm 0
        exact ⟨G.objPreimage (q, hoCat.mk l),
          ⟨(CategoryTheory.Prod.fst _ _).mapIso (G.objObjPreimageIso (q, hoCat.mk l))⟩⟩⟩ }

section Spans

variable {m : ℕ} {P H₀ H₁ G Y E F : NUpleSimplicialSpace.{0} (m + 1)} {p₀ : P ⟶ H₀} {p₁ : P ⟶ H₁}
  {pf : P ⟶ G} {d₂ : Y ⟶ G} {d₀ : Y ⟶ E} {d₁ : Y ⟶ F} (hP : IsPairSpan p₀ p₁)
  (hY : IsPairSpan d₂ d₀) (a₀ : H₀.Obj) (e₀ : E.Obj)

include hP hY

/-- The map to the second part of a span of two pair spans is a weak equivalence. -/
theorem isWeakEquivalence_toTarget_of_isPairSpan (M) :
    IsWeakEquivalence ((toTarget p₀ p₁ pf d₂ d₀ a₀ e₀).app M) :=
  isWeakEquivalence_toTarget hP.segal.kanComplex_level hP.fst_complete.1.kanComplex_level
    hP.snd_complete.1.kanComplex_level hY.fst_complete.1.kanComplex_level
    hY.segal.kanComplex_level hY.snd_complete.1.kanComplex_level hP.weak hY.weak M

/-- The apex of a span of two pair spans is complete. -/
theorem isCompleteNFoldSegal_of_isPairSpan :
    IsCompleteNFoldSegal (apex p₀ p₁ pf d₂ d₀ a₀ e₀) :=
  (isCompleteNFoldSegal_iff_of_isWeakEquivalence _
    (isWeakEquivalence_toTarget_of_isPairSpan hP hY a₀ e₀)
    (kanComplex_apex hP.segal.kanComplex_level hP.fst_complete.1.kanComplex_level
      hP.snd_complete.1.kanComplex_level hY.fst_complete.1.kanComplex_level
      hY.segal.kanComplex_level hY.snd_complete.1.kanComplex_level)
    hP.snd_complete.1.kanComplex_level).2 hP.snd_complete

/-- The map to the second part of a span of two pair spans is an equivalence. -/
theorem isEquivalence_toTarget_of_isPairSpan :
    (hoCat.map (toTarget p₀ p₁ pf d₂ d₀ a₀ e₀)).IsEquivalence :=
  isEquivalence_hoCatMap (isCompleteNFoldSegal_of_isPairSpan hP hY a₀ e₀).1 hP.snd_complete _
    (isWeakEquivalence_toTarget_of_isPairSpan hP hY a₀ e₀)

/-- **The composite is an equivalence** when every family of `F` is the composite with `e₀` of
exactly one family of `P` over `a₀`. -/
theorem isEquivalence_toComposite_of_isPairSpan (hF : IsCompleteNFoldSegal F)
    (h : ∀ M (L : SSet.{0}) (c : SSet.π₀ ((ihom L).obj (F.obj M))),
      ∃! Φ : SSet.π₀ ((ihom L).obj (P.obj M)),
        SSet.mapπ₀ ((ihom L).map (p₀.app M)) Φ =
            constClass L ((H₀.map (toZero M.unop).op).app (op ⦋0⦌) a₀) ∧
          ∃ y : SSet.π₀ ((ihom L).obj (Y.obj M)),
            SSet.mapπ₀ ((ihom L).map (d₂.app M)) y = SSet.mapπ₀ ((ihom L).map (pf.app M)) Φ ∧
            SSet.mapπ₀ ((ihom L).map (d₀.app M)) y =
              constClass L ((E.map (toZero M.unop).op).app (op ⦋0⦌) e₀) ∧
            SSet.mapπ₀ ((ihom L).map (d₁.app M)) y = c) :
    (hoCat.map (toComposite p₀ p₁ pf d₂ d₀ d₁ a₀ e₀)).IsEquivalence :=
  isEquivalence_hoCatMap (isCompleteNFoldSegal_of_isPairSpan hP hY a₀ e₀).1 hF _ fun M =>
    isWeakEquivalence_toComposite hP.segal.kanComplex_level hP.fst_complete.1.kanComplex_level
      hP.snd_complete.1.kanComplex_level hY.fst_complete.1.kanComplex_level
      hY.segal.kanComplex_level hY.snd_complete.1.kanComplex_level hP.weak hY.weak M (h M)

end Spans

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (T : (D.obj (2 : ℕ)).Obj)
  (O : (D.obj (0 : ℕ)).Obj)

/-- The first part. -/
abbrev firstPart : (D.obj (1 : ℕ)).Obj :=
  objMap (D.map (SegalGamma.segalMorphism 2 0)) T

/-- The second part. -/
abbrev secondPart : (D.obj (1 : ℕ)).Obj :=
  objMap (D.map (SegalGamma.segalMorphism 2 1)) T

/-- The fold. -/
abbrev foldObj : (D.obj (1 : ℕ)).Obj :=
  objMap (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T

/-- The unit. -/
abbrev unitObj : (D.obj (1 : ℕ)).Obj :=
  objMap (D.map (SegalGamma.ofFun (m' := 1) ![])) O

variable {T O} (a : ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj)
  (hD : IsSymmetricMonoidalComplete D)

include hD

/-- **Every family of arrows between the ends of a universal arrow is the composite of exactly
one family over the identity of the first part with it.** -/
theorem existsUnique_family (hf : IsUniversalArrow (baseTheory D) (baseHom T O a))
    (hd : IsDualizable (isSymmetricMonoidalComplete_baseTheory D hD).1
      ((hoCat.map ((baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (baseObj (D.obj (2 : ℕ)) T))).as)
    (M : Fin 2 → SimplexCategory) (L : SSet.{0})
    (c : SSet.π₀ ((ihom L).obj (((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).obj (op M)))) :
    ∃! Φ : SSet.π₀ ((ihom L).obj (((D.obj (2 : ℕ)).homSpace T T).obj (op M))),
      SSet.mapπ₀ ((ihom L).map
          ((homSpaceMap (D.map (SegalGamma.segalMorphism 2 0)) T T).app (op M))) Φ =
          constClass L ((((D.obj (1 : ℕ)).homSpace (firstPart T) (firstPart T)).map
            (toZero M).op).app (op ⦋0⦌) ((D.obj (1 : ℕ)).idHom (firstPart T))) ∧
        ∃ y : SSet.π₀ ((ihom L).obj
            (((D.obj (1 : ℕ)).compSpace (foldObj T) (foldObj T) (unitObj O)).obj (op M))),
          SSet.mapπ₀ ((ihom L).map (((D.obj (1 : ℕ)).compFirst _ _ _).app (op M))) y =
              SSet.mapπ₀ ((ihom L).map ((homSpaceMap
                (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T T).app (op M))) Φ ∧
          SSet.mapπ₀ ((ihom L).map (((D.obj (1 : ℕ)).compSecond _ _ _).app (op M))) y =
              constClass L ((((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).map
                (toZero M).op).app (op ⦋0⦌) a) ∧
          SSet.mapπ₀ ((ihom L).map (((D.obj (1 : ℕ)).compComposite _ _ _).app (op M))) y = c := by
  have hX := hD.2 (1 : ℕ)
  have hA := isSymmetricMonoidalComplete_levelTheory L M D hD
  have hb₁ : ∀ z w, Function.Bijective (homClass L M (D.obj (1 : ℕ)) (z := z) (w := w)) :=
    bijective_homClass L M _ (hA.2 (1 : ℕ))
  have hb₂ := bijective_homClass L M (D.obj (2 : ℕ)) (hA.2 (2 : ℕ)) T T
  rw [constClass_eq, constClass_eq]
  obtain ⟨Ψ, ⟨h₀, hΨ⟩, hu⟩ := isUniversalArrow_constant L M T O a hD hf hd
    (hoCat.mk (levelObj L M (D.obj (2 : ℕ)) T)) (Iso.refl _)
    (eqToHom (congrArg hoCat.mk (objMap_map_levelObj L M D _ T)) ≫ homClass L M _ c)
  have hp : ∀ Φ, SSet.mapπ₀ ((ihom L).map
        ((homSpaceMap (D.map (SegalGamma.segalMorphism 2 0)) T T).app (op M))) Φ =
      SSet.π₀.mk ((Canon.constantFamilyMaps L _).app (op ⦋0⦌)
        ((((D.obj (1 : ℕ)).homSpace (firstPart T) (firstPart T)).map (toZero M).op).app (op ⦋0⦌)
          ((D.obj (1 : ℕ)).idHom (firstPart T)))) ↔
      (hoCat.map ((levelTheory L M D).map (SegalGamma.segalMorphism 2 0))).map
        (homClass L M (D.obj (2 : ℕ)) Φ) = 𝟙 _ := by
    intro Φ
    rw [← (hb₁ _ _).1.eq_iff, homClass_idHom, ← homSpaceMapOfEq_rfl,
      homClass_map L M (D.obj (2 : ℕ)) _ rfl rfl (objMap_map_levelObj L M D _ T)
        (objMap_map_levelObj L M D _ T)]
    exact conj_eq_id_iff (congrArg hoCat.mk (objMap_map_levelObj L M D _ T)) _
  have hq : ∀ Φ, (∃ y, SSet.mapπ₀ ((ihom L).map (((D.obj (1 : ℕ)).compFirst
        (foldObj T) (foldObj T) (unitObj O)).app (op M))) y =
          SSet.mapπ₀ ((ihom L).map ((homSpaceMap
            (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T T).app (op M))) Φ ∧
        SSet.mapπ₀ ((ihom L).map (((D.obj (1 : ℕ)).compSecond _ _ _).app (op M))) y =
          SSet.π₀.mk ((Canon.constantFamilyMaps L _).app (op ⦋0⦌)
            ((((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).map (toZero M).op).app
              (op ⦋0⦌) a)) ∧
        SSet.mapπ₀ ((ihom L).map (((D.obj (1 : ℕ)).compComposite _ _ _).app (op M))) y = c) ↔
      (hoCat.map ((levelTheory L M D).map (SegalGamma.ofFun (m' := 1) ![1, 1]))).map
          (homClass L M (D.obj (2 : ℕ)) Φ) ≫ levelHom L M T O a =
        eqToHom (congrArg hoCat.mk (objMap_map_levelObj L M D _ T)) ≫ homClass L M _ c := by
    intro Φ
    refine Iff.trans ?_ (conj_comp_eq_iff _ _ _ _).symm
    have eb := homClass_map L M (D.obj (2 : ℕ)) (D.map (SegalGamma.ofFun (m' := 1) ![1, 1]))
      (hz := rfl) (hw := rfl) (objMap_map_levelObj L M D _ T) (objMap_map_levelObj L M D _ T) Φ
    rw [homSpaceMapOfEq_rfl] at eb
    refine Iff.trans ?_ (Iff.of_eq (congrArg (fun t => t ≫ _ = _) eb))
    have hY := (isPairSpan_comp hX (foldObj T) (foldObj T) (unitObj O))
    constructor
    · rintro ⟨y, h₁, h₂, h₃⟩
      have := homClass_comp L M (D.obj (1 : ℕ)) y
      rwa [h₁, h₂, h₃] at this
    · intro h
      have := hY.segal.kanComplex_level (op M)
      have := hY.fst_complete.1.kanComplex_level (op M)
      have := hY.snd_complete.1.kanComplex_level (op M)
      have hw : IsWeakEquivalence (lift
          (((D.obj (1 : ℕ)).compFirst (foldObj T) (foldObj T) (unitObj O)).app (op M))
          (((D.obj (1 : ℕ)).compSecond (foldObj T) (foldObj T) (unitObj O)).app (op M))) :=
        hY.weak (op M)
      obtain ⟨y, h₁, h₂⟩ := exists_π₀_ihom_pair (L := L) hw
        (SSet.mapπ₀ ((ihom L).map ((homSpaceMap
          (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T T).app (op M))) Φ)
        (SSet.π₀.mk ((Canon.constantFamilyMaps L _).app (op ⦋0⦌)
          ((((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).map (toZero M).op).app (op ⦋0⦌) a)))
      refine ⟨y, h₁, h₂, (hb₁ _ _).1 ?_⟩
      rw [← homClass_comp, h₁, h₂]
      exact h
  obtain ⟨Φ, rfl⟩ := hb₂.2 Ψ
  refine ⟨Φ, ⟨(hp Φ).2 h₀, (hq Φ).2 hΨ⟩, fun Φ' h' => hb₂.1 (hu _ ⟨?_, (hq Φ').1 h'.2⟩)⟩
  exact (hp Φ').1 h'.1

omit hD

/-- The endomorphisms of the second part with witnesses of their composites with the arrow. -/
abbrev whiskerApex : NUpleSimplicialSpace.{0} 2 :=
  apex (homSpaceMap (D.map (SegalGamma.segalMorphism 2 0)) T T)
    (homSpaceMap (D.map (SegalGamma.segalMorphism 2 1)) T T)
    (homSpaceMap (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T T)
    ((D.obj (1 : ℕ)).compFirst (foldObj T) (foldObj T) (unitObj O))
    ((D.obj (1 : ℕ)).compSecond (foldObj T) (foldObj T) (unitObj O))
    ((D.obj (1 : ℕ)).idHom (firstPart T)) a

/-- The endomorphism of the second part. -/
abbrev whiskerTarget : whiskerApex a ⟶
    (D.obj (1 : ℕ)).homSpace (secondPart T) (secondPart T) :=
  toTarget _ _ _ _ _ _ _

/-- The composite with the arrow. -/
abbrev whiskerComposite : whiskerApex a ⟶ (D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O) :=
  toComposite _ _ _ _ _ ((D.obj (1 : ℕ)).compComposite (foldObj T) (foldObj T) (unitObj O)) _ _

include hD

/-- The apex is complete. -/
theorem isCompleteNFoldSegal_whiskerApex : IsCompleteNFoldSegal (whiskerApex a) :=
  isCompleteNFoldSegal_of_isPairSpan ((isPairSpan_segal hD).homSpace T T)
    (isPairSpan_comp (hD.2 (1 : ℕ)) (foldObj T) (foldObj T) (unitObj O)) _ _

/-- The endomorphism leg is an equivalence of homotopy categories. -/
theorem isEquivalence_whiskerTarget : (hoCat.map (whiskerTarget a)).IsEquivalence :=
  isEquivalence_toTarget_of_isPairSpan ((isPairSpan_segal hD).homSpace T T)
    (isPairSpan_comp (hD.2 (1 : ℕ)) (foldObj T) (foldObj T) (unitObj O)) _ _

/-- **Composition with a universal arrow is an equivalence.** -/
theorem isEquivalence_whiskerComposite (hf : IsUniversalArrow (baseTheory D) (baseHom T O a))
    (hd : IsDualizable (isSymmetricMonoidalComplete_baseTheory D hD).1
      ((hoCat.map ((baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (baseObj (D.obj (2 : ℕ)) T))).as) :
    (hoCat.map (whiskerComposite a)).IsEquivalence :=
  isEquivalence_toComposite_of_isPairSpan (m := 1)
    (pf := homSpaceMap (D.map (SegalGamma.ofFun (m' := 1) ![1, 1])) T T)
    (d₁ := (D.obj (1 : ℕ)).compComposite (foldObj T) (foldObj T) (unitObj O))
    ((isPairSpan_segal hD).homSpace T T)
    (isPairSpan_comp (hD.2 (1 : ℕ)) (foldObj T) (foldObj T) (unitObj O)) _ _
    (isCompleteNFoldSegal_homSpace (hD.2 (1 : ℕ)) _ _)
    fun K => existsUnique_family a hD hf hd K.unop

end HigherFusion.PairingSpan

end
