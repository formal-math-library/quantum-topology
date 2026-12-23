import Canon.Bridge.Proofs.FactorizationHomology.StandardAlgebra.Powers

/-!
# The values at the standard families of planes

Families of sets of components are completed by four more objects, standing for the families of
`0`, `1`, `2` and `3` sets with one point each; there the value is the family of as many copies
of the comodules over `H`.

* `FactorizationHomology.Bridge.Tagged`: the completed category;
* `stdPseudo`: the coherent data with these values.
-/

universe w

open CategoryTheory Limits PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

/-- The family of `n` sets with one point each. -/
def stdComp (n : ℕ) : CompFam.{w} :=
  ⟨n, fun _ => PUnit.{w + 1}, fun _ => inferInstance⟩

/-- The family of sets of an object of `Tagged`. -/
def tagComp : CompFam.{w} ⊕ Fin 4 → CompFam.{w}
  | Sum.inl X => X
  | Sum.inr n => stdComp n.1

/-- Families of sets of components, with four more objects for the standard ones. -/
abbrev Tagged : Type (w + 2) :=
  InducedCategory CompFam.{w} tagComp.{w}

/-- The standard object of `n` planes. -/
abbrev stdTag (n : Fin 4) : Tagged.{w} :=
  Sum.inr n

/-- An adjoint equivalence between two members, cocontinuous and linear. -/
structure MemberEquiv {k : Type w} [CommRing k] (C D : Pr.{w, w, w+1} k) where
  /-- The functor. -/
  functor : C.carrier ⥤ D.carrier
  /-- The functor back. -/
  inverse : D.carrier ⥤ C.carrier
  functor_mem : functor.Additive ∧ functor.Linear k ∧ PreservesColimitsOfSize.{w, w} functor
  inverse_mem : inverse.Additive ∧ inverse.Linear k ∧ PreservesColimitsOfSize.{w, w} inverse
  /-- The first isomorphism. -/
  unitIso : functor ⋙ inverse ≅ 𝟭 C.carrier
  /-- The second isomorphism. -/
  counitIso : inverse ⋙ functor ≅ 𝟭 D.carrier
  triangle : ∀ x, counitIso.inv.app (functor.obj x) ≫ functor.map (unitIso.hom.app x) =
    𝟙 (functor.obj x)

namespace MemberEquiv

variable {k : Type w} [CommRing k] {m : ℕ} {C D : Fin m → Pr.{w, w, w+1} k}
  (E : ∀ i, MemberEquiv (C i) (D i))

/-- The morphism of families of the functors. -/
abbrev toHom : PrOp.Fam.of C ⟶ PrOp.Fam.of D :=
  coordwise (fun i => (E i).functor) (fun i => (E i).functor_mem.1)
    (fun i => (E i).functor_mem.2.1) fun i => (E i).functor_mem.2.2

/-- The morphism of families of the functors back. -/
abbrev backHom : PrOp.Fam.of D ⟶ PrOp.Fam.of C :=
  coordwise (fun i => (E i).inverse) (fun i => (E i).inverse_mem.1)
    (fun i => (E i).inverse_mem.2.1) fun i => (E i).inverse_mem.2.2

/-- The first isomorphism, member by member. -/
def unitCell : toHom E ≫ backHom E ⟶ 𝟙 (PrOp.Fam.of C) :=
  coordwiseIso fun i => (E i).unitIso

/-- The second isomorphism, member by member and inverted. -/
def counitCell : 𝟙 (PrOp.Fam.of D) ⟶ backHom E ≫ toHom E :=
  Groupoid.inv (coordwiseIso (fun i => (E i).counitIso) : backHom E ≫ toHom E ⟶ 𝟙 _)

theorem toHom_triangle (x : (PrOp.Fam.of C).total) :
    cellApp (counitCell E) ((Hom.functor (toHom E)).obj x) ≫
      (Hom.functor (toHom E)).map (cellApp (unitCell E) x) =
      𝟙 ((Hom.functor (toHom E)).obj x) :=
  funext fun i => (E i).triangle (x i)

end MemberEquiv

variable (k : Type w) [Field k] (H : Type w) [CommRing H] [HopfAlgebra k H]

/-- The comodules over `H`, as a locally presentable linear category. -/
abbrev comodPr : Pr.{w, w, w+1} k :=
  haveI := isLocallyPresentable_comod k H
  ⟨Comod.{w, w, w} k H⟩

/-- As many copies of the comodules as the standard object has members. -/
def stdCat : ∀ n : Fin 4, Fin n.1 → Pr.{w, w, w+1} k
  | 0 => ![]
  | 1 => fun _ => comodPr k H
  | 2 => ![comodPr k H, comodPr k H]
  | 3 => ![comodPr k H, comodPr k H, comodPr k H]

/-- Comodules as representations of the power of a point. -/
def pointEquiv : MemberEquiv (comodPr k H) ((repFam k H (stdComp.{w} 1)).2 ⟨0, Nat.one_pos⟩) where
  functor := toPow k H
  inverse := fromPow k H
  functor_mem := ⟨inferInstanceAs (toPow k H).Additive, inferInstanceAs ((toPow k H).Linear k),
    inferInstanceAs (PreservesColimitsOfSize.{w, w} (toPow k H))⟩
  inverse_mem := ⟨inferInstanceAs (fromPow k H).Additive, inferInstanceAs ((fromPow k H).Linear k),
    inferInstanceAs (PreservesColimitsOfSize.{w, w} (fromPow k H))⟩
  unitIso := toPowUnit k H
  counitIso := toPowCounit k H
  triangle := toPow_triangle k H

/-- The equivalence at a member of a standard object. -/
def stdEquiv : ∀ (n : Fin 4) (i : Fin n.1),
    MemberEquiv (stdCat k H n i) ((repFam k H (stdComp.{w} n.1)).2 i)
  | 0, i => i.elim0
  | 1, _ => pointEquiv k H
  | 2, ⟨0, _⟩ => pointEquiv k H
  | 2, ⟨1, _⟩ => pointEquiv k H
  | 3, ⟨0, _⟩ => pointEquiv k H
  | 3, ⟨1, _⟩ => pointEquiv k H
  | 3, ⟨2, _⟩ => pointEquiv k H

/-- The family at an object. -/
def stdValue : Tagged.{w} → PrOp.Fam.{w} k
  | Sum.inl X => repFam k H X
  | Sum.inr n => PrOp.Fam.of (stdCat k H n)

/-- The coherent data of representations of powers on the completed category. -/
def repTagged : PseudoData k Tagged.{w} where
  obj a := repFam k H (tagComp a)
  map f := repHom k H f.hom
  cell h := repCellOf k H (congrArg InducedCategory.Hom.hom h)
  unit a := repUnit k H (tagComp a)
  cell_unit a := (repPseudo k H).cell_unit (tagComp a)
  cocycle _ _ _ _ x := repPseudo_cocycle k H _ _ _ _ x

/-- To the representations. -/
def stdTo : ∀ a : Tagged.{w}, stdValue k H a ⟶ repFam k H (tagComp a)
  | Sum.inl _ => 𝟙 _
  | Sum.inr n => MemberEquiv.toHom (stdEquiv k H n)

/-- Back from the representations. -/
def stdBack : ∀ a : Tagged.{w}, repFam k H (tagComp a) ⟶ stdValue k H a
  | Sum.inl _ => 𝟙 _
  | Sum.inr n => MemberEquiv.backHom (stdEquiv k H n)

/-- The second isomorphism, inverted. -/
def stdEps : ∀ a : Tagged.{w}, 𝟙 (repFam k H (tagComp a)) ⟶ stdBack k H a ≫ stdTo k H a
  | Sum.inl X => 𝟙 (𝟙 (repFam k H X))
  | Sum.inr n => MemberEquiv.counitCell (stdEquiv k H n)

/-- The first isomorphism. -/
def stdDelta : ∀ a : Tagged.{w}, stdTo k H a ≫ stdBack k H a ⟶ 𝟙 (stdValue k H a)
  | Sum.inl X => 𝟙 (𝟙 (repFam k H X))
  | Sum.inr n => MemberEquiv.unitCell (stdEquiv k H n)

/-- The coherent data with the comodules at the standard objects. -/
def stdPseudo : PseudoData k Tagged.{w} :=
  (repTagged k H).transport (stdValue k H) (stdTo k H) (stdBack k H) (stdEps k H) (stdDelta k H)
    fun a x => match a with
      | Sum.inl _ => Category.id_comp _
      | Sum.inr n => MemberEquiv.toHom_triangle (stdEquiv k H n) x

end FactorizationHomology.Bridge

end
