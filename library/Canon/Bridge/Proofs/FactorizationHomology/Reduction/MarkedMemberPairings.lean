/-
Families of marked surfaces as paired objects of the reading.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ElementPairs
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRound
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PairSelections

/-!
# Pairs and triples as paired objects

In the reading of a symmetric monoidal map, two marked surfaces stand for the pairs of their values,
three for the pairs of the first two and the last, and no surface for a point.

* `FactorizationHomology.Bridge.inertTo_jointly_mono`: the morphisms to the members determine
  morphisms of families.
* `pairPairing`, `triplePairing`: the pairings.
* `noMembers_hom_ext`, `noMembersHom`: morphisms and maps at no surface.
-/

universe v u w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

/-- Morphisms with equal composites with the morphisms to the members are equal. -/
theorem inertTo_jointly_mono {X Y : coveringClass.{w + 1}.Wide} {f g : X ⟶ Y}
    (h : ∀ j, f ≫ inertTo Y j = g ≫ inertTo Y j) : f = g :=
  markedHom_ext fun i => by
    have e : ∀ j, Fam.compComponent (f.1.1 i) (Fam.memberHom Y.fam j).1 =
        Fam.compComponent (g.1.1 i) (Fam.memberHom Y.fam j).1 := fun j =>
      (comp_inertTo_apply f j i).symm.trans
        ((congrArg (fun F => F.1.1 i) (h j)).trans (comp_inertTo_apply g j i))
    rcases hf : f.1.1 i with ⟨⟩ | ⟨j, a⟩ <;> rcases hg : g.1.1 i with ⟨⟩ | ⟨j', b⟩
    · rfl
    · have := e j'
      rw [hf, hg, comp_member_self] at this
      exact (Sum.inl_ne_inr this).elim
    · have := e j
      rw [hf, hg, comp_member_self] at this
      exact (Sum.inr_ne_inl this).elim
    · have := e j
      rw [hf, hg, comp_member_self] at this
      by_cases hj : j' = j
      · subst hj
        rw [comp_member_self] at this
        exact congrArg (fun c => (Sum.inr ⟨j', c⟩ : Fam.Component X.fam Y.fam i))
          (eq_of_heq (Sigma.mk.inj (Sum.inr.inj this)).2)
      · rw [comp_member_ne hj] at this
        exact (Sum.inr_ne_inl this).elim

/-- Three functors which are jointly an equivalence into a product over three indices are one
into the iterated binary product. -/
theorem isEquivalence_prod'_prod'_of_pi' {A : Type*} [Category A] {C : Fin 3 → Type*}
    [∀ i, Category (C i)] (F : ∀ i, A ⥤ C i) [(Functor.pi' F).IsEquivalence] :
    ((Functor.prod' (F 0) (F 1)).prod' (F 2)).IsEquivalence := by
  let E : (∀ i, C i) ⥤ (C 0 × C 1) × C 2 :=
    (Functor.prod' (Pi.eval C 0) (Pi.eval C 1)).prod' (Pi.eval C 2)
  have : E.Faithful := ⟨fun {x y f g} h => funext fun i => by
    fin_cases i
    exacts [congrArg (fun p => p.1.1) h, congrArg (fun p => p.1.2) h, congrArg (fun p => p.2) h]⟩
  have : E.Full := ⟨fun {x y} f =>
    ⟨Fin.cons f.1.1 (Fin.cons f.1.2 (Fin.cons f.2 finZeroElim)), rfl⟩⟩
  have : E.EssSurj := ⟨fun p =>
    ⟨Fin.cons p.1.1 (Fin.cons p.1.2 (Fin.cons p.2 finZeroElim)), ⟨Iso.refl _⟩⟩⟩
  have : E.IsEquivalence := { }
  exact inferInstanceAs (Functor.pi' F ⋙ E).IsEquivalence

/-- A functor and a further one are jointly an equivalence when they are so after an equivalence
into a product. -/
theorem isEquivalence_prod'_of_comp {T P C A B : Type*} [Category T] [Category P] [Category C]
    [Category A] [Category B] (G : T ⥤ P) (c : T ⥤ C) {g₀ : P ⥤ A} {g₁ : P ⥤ B} {p₀ : T ⥤ A}
    {p₁ : T ⥤ B} (e₀ : G ⋙ g₀ ≅ p₀) (e₁ : G ⋙ g₁ ≅ p₁) [(g₀.prod' g₁).IsEquivalence]
    [((p₀.prod' p₁).prod' c).IsEquivalence] : (G.prod' c).IsEquivalence := by
  let H := (g₀.prod' g₁).prod (𝟭 C)
  have : H.IsEquivalence :=
    ((g₀.prod' g₁).asEquivalence.prod CategoryTheory.Equivalence.refl).isEquivalence_functor
  let e : G.prod' c ⋙ H ≅ (p₀.prod' p₁).prod' c :=
    NatIso.ofComponents (fun x => Iso.prod (Iso.prod (e₀.app x) (e₁.app x)) (Iso.refl _))
      fun {x y} f => Prod.ext (Prod.ext (e₀.hom.naturality f) (e₁.hom.naturality f))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
  have : (G.prod' c ⋙ H).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right (G.prod' c) H

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  (A B C : MarkedPointSurface.{w + 1})

include h hG in
theorem isEquivalence_pairPicks :
    (((markedReading 𝔾).app (X := ⟨markedPair A B, trivial⟩) (Y := ⟨markedOne A, trivial⟩)
        (inertTo (markedPair A B) (0 : Fin 2))).prod'
      ((markedReading 𝔾).app (X := ⟨markedPair A B, trivial⟩) (Y := ⟨markedOne B, trivial⟩)
        (inertTo (markedPair A B) (1 : Fin 2)))).IsEquivalence :=
  have := isEquivalence_markedPicks h hG ⟨markedPair A B, trivial⟩
  isEquivalence_prod'_of_pi' fun i : Fin 2 =>
    ((markedReading 𝔾).map ⟨markedPair A B, trivial⟩
      (memberSingle ⟨markedPair A B, trivial⟩ i)).obj ⟨inertTo (markedPair A B) i⟩

/-- Two marked surfaces stand for pairs. -/
def pairPairing :
    (markedReading 𝔾).Pairing ⟨markedOne A, trivial⟩ ⟨markedOne B, trivial⟩
      ⟨markedPair A B, trivial⟩ where
  fst := inertTo (markedPair A B) (0 : Fin 2)
  snd := inertTo (markedPair A B) (1 : Fin 2)
  base_ext f g h₀ h₁ := inertTo_jointly_mono fun j => by
    fin_cases j
    exacts [h₀, h₁]
  isEquivalence := isEquivalence_pairPicks h hG A B

include h hG in
theorem isEquivalence_triplePicks :
    ((((markedReading 𝔾).app (X := ⟨markedTriple A B C, trivial⟩) (Y := ⟨markedOne A, trivial⟩)
        (inertTo (markedTriple A B C) (0 : Fin 3))).prod'
      ((markedReading 𝔾).app (X := ⟨markedTriple A B C, trivial⟩) (Y := ⟨markedOne B, trivial⟩)
        (inertTo (markedTriple A B C) (1 : Fin 3)))).prod'
      ((markedReading 𝔾).app (X := ⟨markedTriple A B C, trivial⟩) (Y := ⟨markedOne C, trivial⟩)
        (inertTo (markedTriple A B C) (2 : Fin 3)))).IsEquivalence :=
  have := isEquivalence_markedPicks h hG ⟨markedTriple A B C, trivial⟩
  isEquivalence_prod'_prod'_of_pi' fun i : Fin 3 =>
    ((markedReading 𝔾).map ⟨markedTriple A B C, trivial⟩
      (memberSingle ⟨markedTriple A B C, trivial⟩ i)).obj ⟨inertTo (markedTriple A B C) i⟩

include h hG in
theorem isEquivalence_keepFirstPicks :
    (((markedReading 𝔾).app (X := ⟨markedTriple A B C, trivial⟩) (Y := ⟨markedPair A B, trivial⟩)
        (keepFirstTwo A B C)).prod'
      ((markedReading 𝔾).app (X := ⟨markedTriple A B C, trivial⟩) (Y := ⟨markedOne C, trivial⟩)
        (inertTo (markedTriple A B C) (2 : Fin 3)))).IsEquivalence :=
  @isEquivalence_prod'_of_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((markedReading 𝔾).mapComp (D := ⟨markedTriple A B C, trivial⟩)
      (D' := ⟨markedPair A B, trivial⟩) (D'' := ⟨markedOne A, trivial⟩) (keepFirstTwo A B C)
      (inertTo (markedPair A B) (0 : Fin 2)) (inertTo (markedTriple A B C) (0 : Fin 3))
      (keepFirstTwo_inertTo_zero A B C)).symm
    ((markedReading 𝔾).mapComp (D := ⟨markedTriple A B C, trivial⟩)
      (D' := ⟨markedPair A B, trivial⟩) (D'' := ⟨markedOne B, trivial⟩) (keepFirstTwo A B C)
      (inertTo (markedPair A B) (1 : Fin 2)) (inertTo (markedTriple A B C) (1 : Fin 3))
      (keepFirstTwo_inertTo_one A B C)).symm
    (isEquivalence_pairPicks h hG A B) (isEquivalence_triplePicks h hG A B C)

/-- Three marked surfaces stand for pairs of the first two and the last. -/
def triplePairing :
    (markedReading 𝔾).Pairing ⟨markedPair A B, trivial⟩ ⟨markedOne C, trivial⟩
      ⟨markedTriple A B C, trivial⟩ where
  fst := keepFirstTwo A B C
  snd := inertTo (markedTriple A B C) (2 : Fin 3)
  base_ext f g h₀ h₁ := inertTo_jointly_mono fun j => by
    fin_cases j
    · exact ((congrArg (f ≫ ·) (keepFirstTwo_inertTo_zero A B C)).symm.trans
        (Category.assoc _ _ _).symm).trans (((congrArg (· ≫ _) h₀).trans
          (Category.assoc _ _ _)).trans (congrArg (g ≫ ·) (keepFirstTwo_inertTo_zero A B C)))
    · exact ((congrArg (f ≫ ·) (keepFirstTwo_inertTo_one A B C)).symm.trans
        (Category.assoc _ _ _).symm).trans (((congrArg (· ≫ _) h₀).trans
          (Category.assoc _ _ _)).trans (congrArg (g ≫ ·) (keepFirstTwo_inertTo_one A B C)))
    · exact h₁
  isEquivalence := isEquivalence_keepFirstPicks h hG A B C

theorem noMembers_hom_ext {X : coveringClass.{w + 1}.Wide} (f g : X ⟶ noMembers) : f = g :=
  markedHom_ext fun i => by
    rcases f.1.1 i with ⟨⟩ | ⟨j, -⟩
    · rcases g.1.1 i with ⟨⟩ | ⟨j, -⟩
      · rfl
      · exact Fin.elim0 j
    · exact Fin.elim0 j

include h in
/-- The value at no surface is a point. -/
@[instance_reducible] def noMembersHom (u v : (markedReading 𝔾).obj ⟨noMembers, trivial⟩) :
    Unique (u ⟶ v) where
  default := fun i => Fin.elim0 (Fin.cast (card_markedData h ⟨noMembers, trivial⟩) i)
  uniq _ := funext fun i => Fin.elim0 (Fin.cast (card_markedData h ⟨noMembers, trivial⟩) i)

end FactorizationHomology.Bridge

end
