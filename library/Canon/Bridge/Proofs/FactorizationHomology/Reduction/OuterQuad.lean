/-
Members of families of four marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMemberPairings
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedQuadLayers

/-!
# Four marked surfaces as paired objects

* `FactorizationHomology.Bridge.keepFirstThree`, `dropFirstMember`: three of four members.
* `outerQuadPairing`: four marked surfaces stand for pairs of the first three and the last.
-/

universe v u w

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

/-- Four functors which are jointly an equivalence into a product over four indices are one into
the iterated binary product. -/
theorem isEquivalence_prod'_four_of_pi' {A : Type*} [Category A] {C : Fin 4 → Type*}
    [∀ i, Category (C i)] (F : ∀ i, A ⥤ C i) [(Functor.pi' F).IsEquivalence] :
    (((Functor.prod' (F 0) (F 1)).prod' (F 2)).prod' (F 3)).IsEquivalence := by
  let E : (∀ i, C i) ⥤ ((C 0 × C 1) × C 2) × C 3 :=
    ((Functor.prod' (Pi.eval C 0) (Pi.eval C 1)).prod' (Pi.eval C 2)).prod' (Pi.eval C 3)
  have : E.Faithful := ⟨fun {x y f g} h => funext fun i => by
    fin_cases i
    exacts [congrArg (fun p => p.1.1.1) h, congrArg (fun p => p.1.1.2) h,
      congrArg (fun p => p.1.2) h, congrArg (fun p => p.2) h]⟩
  have : E.Full := ⟨fun {x y} f => ⟨Fin.cons f.1.1.1 (Fin.cons f.1.1.2
    (Fin.cons f.1.2 (Fin.cons f.2 finZeroElim))), rfl⟩⟩
  have : E.EssSurj := ⟨fun p => ⟨Fin.cons p.1.1.1 (Fin.cons p.1.1.2
    (Fin.cons p.1.2 (Fin.cons p.2 finZeroElim))), ⟨Iso.refl _⟩⟩⟩
  have : E.IsEquivalence := { }
  exact inferInstanceAs (Functor.pi' F ⋙ E).IsEquivalence

variable (A B C D : MarkedPointSurface.{w + 1})

/-- The components that keep the first three of four members. -/
def keepFirstThreeComponent :
    ∀ i : Fin 4, Fam.Component (markedQuad A B C D).fam (markedTriple A B C).fam i
  | 0 => Sum.inr ⟨(0 : Fin 3), 𝟙 A⟩
  | 1 => Sum.inr ⟨(1 : Fin 3), 𝟙 B⟩
  | 2 => Sum.inr ⟨(2 : Fin 3), 𝟙 C⟩
  | 3 => Sum.inl PUnit.unit

theorem val_eq_of_keepFirstThree {i : Fin 4} {j : Fin 3} {f}
    (h : keepFirstThreeComponent A B C D i = Sum.inr ⟨j, f⟩) : i.val = j.val := by
  revert f
  fin_cases i <;> intro f h
  · exact congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
  · exact congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
  · exact congrArg Fin.val (Sigma.mk.inj (Sum.inr.inj h)).1
  · exact absurd h Sum.inl_ne_inr

/-- Keeping the first three of four. -/
def keepFirstThree : markedQuad A B C D ⟶ markedTriple A B C :=
  ⟨⟨keepFirstThreeComponent A B C D, fun _ _ f _ => injective_markedForget_map f,
      fun i i' j f f' hne h h' => absurd (Fin.ext ((val_eq_of_keepFirstThree A B C D h).trans
        (val_eq_of_keepFirstThree A B C D h').symm)) hne⟩,
    fun j q hq => by
      fin_cases j
      exacts [⟨(0 : Fin 4), 𝟙 A, rfl, hits_id A q hq⟩, ⟨(1 : Fin 4), 𝟙 B, rfl, hits_id B q hq⟩,
        ⟨(2 : Fin 4), 𝟙 C, rfl, hits_id C q hq⟩]⟩

/-- The components that keep the last three of four members. -/
def dropFirstComponent :
    ∀ i : Fin 4, Fam.Component (markedQuad A B C D).fam (markedTriple B C D).fam i
  | 0 => Sum.inl PUnit.unit
  | 1 => Sum.inr ⟨(0 : Fin 3), 𝟙 B⟩
  | 2 => Sum.inr ⟨(1 : Fin 3), 𝟙 C⟩
  | 3 => Sum.inr ⟨(2 : Fin 3), 𝟙 D⟩

theorem val_eq_of_dropFirst {i : Fin 4} {j : Fin 3} {f}
    (h : dropFirstComponent A B C D i = Sum.inr ⟨j, f⟩) : i.val = j.val + 1 := by
  revert f
  fin_cases i <;> intro f h
  · exact absurd h Sum.inl_ne_inr
  all_goals exact (congrArg (fun j : Fin 3 => j.val + 1) (Sigma.mk.inj (Sum.inr.inj h)).1)

/-- Keeping the last three of four. -/
def dropFirstMember : markedQuad A B C D ⟶ markedTriple B C D :=
  ⟨⟨dropFirstComponent A B C D, fun _ _ f _ => injective_markedForget_map f,
      fun i i' j f f' hne h h' => absurd (Fin.ext ((val_eq_of_dropFirst A B C D h).trans
        (val_eq_of_dropFirst A B C D h').symm)) hne⟩,
    fun j q hq => by
      fin_cases j
      exacts [⟨(1 : Fin 4), 𝟙 B, rfl, hits_id B q hq⟩, ⟨(2 : Fin 4), 𝟙 C, rfl, hits_id C q hq⟩,
        ⟨(3 : Fin 4), 𝟙 D, rfl, hits_id D q hq⟩]⟩

theorem keepFirstThree_inertTo :
    keepFirstThree A B C D ≫ inertTo (markedTriple A B C) (0 : Fin 3) =
        inertTo (markedQuad A B C D) (0 : Fin 4) ∧
      keepFirstThree A B C D ≫ inertTo (markedTriple A B C) (1 : Fin 3) =
        inertTo (markedQuad A B C D) (1 : Fin 4) ∧
      keepFirstThree A B C D ≫ inertTo (markedTriple A B C) (2 : Fin 3) =
        inertTo (markedQuad A B C D) (2 : Fin 4) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine markedHom_ext fun i => ?_ <;>
    rw [comp_inertTo_apply, inertTo_val] <;> fin_cases i
  exacts [comp_member_self _, comp_member_ne (show (1 : Fin 3) ≠ 0 by decide) _,
    comp_member_ne (show (2 : Fin 3) ≠ 0 by decide) _, rfl,
    comp_member_ne (show (0 : Fin 3) ≠ 1 by decide) _, comp_member_self _,
    comp_member_ne (show (2 : Fin 3) ≠ 1 by decide) _, rfl,
    comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _,
    comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _, comp_member_self _, rfl]

theorem dropFirstMember_inertTo :
    dropFirstMember A B C D ≫ inertTo (markedTriple B C D) (2 : Fin 3) =
      inertTo (markedQuad A B C D) (3 : Fin 4) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    exacts [rfl, comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _,
      comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _, comp_member_self _]

theorem dropFirstMember_keepFirstTwo :
    dropFirstMember A B C D ≫ keepFirstTwo B C D =
      keepFirstThree A B C D ≫ keepLastTwo A B C :=
  markedHom_ext fun i => by fin_cases i <;> rfl

variable {A B C D}

/-- Components in one member with equal embeddings are equal. -/
theorem inrComponent_congr {X Y : coveringClass.{w + 1}.Wide} (i : Fin X.fam.1) (j : Fin Y.fam.1)
    {f g : X.fam.2 i ⟶ Y.fam.2 j} (h : f = g) :
    (Sum.inr ⟨j, f⟩ : Fam.Component X.fam Y.fam i) = Sum.inr ⟨j, g⟩ :=
  congrArg (fun m => (Sum.inr ⟨j, m⟩ : Fam.Component X.fam Y.fam i)) h

/-- A morphism out of four members composed with one that has given components. -/
theorem quadHom_comp {Y Z : coveringClass.{w + 1}.Wide} (α : Fin 4 → Fin Y.fam.1)
    {f₀ : A ⟶ Y.fam.2 (α 0)} {f₁ : B ⟶ Y.fam.2 (α 1)} {f₂ : C ⟶ Y.fam.2 (α 2)}
    {f₃ : D ⟶ Y.fam.2 (α 3)} {hd hc} (G : Y ⟶ Z) (γ : Fin 4 → Fin Z.fam.1)
    {g₀ : A ⟶ Z.fam.2 (γ 0)} {g₁ : B ⟶ Z.fam.2 (γ 1)} {g₂ : C ⟶ Z.fam.2 (γ 2)}
    {g₃ : D ⟶ Z.fam.2 (γ 3)} {hd' hc'}
    (e₀ : ∃ u, G.1.1 (α 0) = Sum.inr ⟨γ 0, u⟩ ∧ f₀ ≫ u = g₀)
    (e₁ : ∃ u, G.1.1 (α 1) = Sum.inr ⟨γ 1, u⟩ ∧ f₁ ≫ u = g₁)
    (e₂ : ∃ u, G.1.1 (α 2) = Sum.inr ⟨γ 2, u⟩ ∧ f₂ ≫ u = g₂)
    (e₃ : ∃ u, G.1.1 (α 3) = Sum.inr ⟨γ 3, u⟩ ∧ f₃ ≫ u = g₃) :
    quadHom α f₀ f₁ f₂ f₃ hd hc ≫ G = quadHom γ g₀ g₁ g₂ g₃ hd' hc' :=
  markedHom_ext fun i => by
    obtain ⟨u₀, h₀, rfl⟩ := e₀
    obtain ⟨u₁, h₁, rfl⟩ := e₁
    obtain ⟨u₂, h₂, rfl⟩ := e₂
    obtain ⟨u₃, h₃, rfl⟩ := e₃
    fin_cases i
    exacts [Fam.compComponent_inr_of_eq_inr (X := (markedQuad A B C D).fam) (i := (0 : Fin 4))
        f₀ h₀,
      Fam.compComponent_inr_of_eq_inr (X := (markedQuad A B C D).fam) (i := (1 : Fin 4)) f₁ h₁,
      Fam.compComponent_inr_of_eq_inr (X := (markedQuad A B C D).fam) (i := (2 : Fin 4)) f₂ h₂,
      Fam.compComponent_inr_of_eq_inr (X := (markedQuad A B C D).fam) (i := (3 : Fin 4)) f₃ h₃]

variable (A B C D)

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)

include h hG in
theorem isEquivalence_keepFirstThreePicks :
    (((markedReading 𝔾).app (X := ⟨markedQuad A B C D, trivial⟩)
        (Y := ⟨markedTriple A B C, trivial⟩) (keepFirstThree A B C D)).prod'
      ((markedReading 𝔾).app (X := ⟨markedQuad A B C D, trivial⟩) (Y := ⟨markedOne D, trivial⟩)
        (inertTo (markedQuad A B C D) (3 : Fin 4)))).IsEquivalence :=
  have := isEquivalence_markedPicks h hG ⟨markedQuad A B C D, trivial⟩
  have : ((((markedReading 𝔾).app (X := ⟨markedQuad A B C D, trivial⟩)
        (Y := ⟨markedOne A, trivial⟩)
        (inertTo (markedQuad A B C D) (0 : Fin 4))).prod'
      ((markedReading 𝔾).app (X := ⟨markedQuad A B C D, trivial⟩) (Y := ⟨markedOne B, trivial⟩)
        (inertTo (markedQuad A B C D) (1 : Fin 4)))).prod'
      ((markedReading 𝔾).app (X := ⟨markedQuad A B C D, trivial⟩) (Y := ⟨markedOne C, trivial⟩)
        (inertTo (markedQuad A B C D) (2 : Fin 4))) |>.prod'
      ((markedReading 𝔾).app (X := ⟨markedQuad A B C D, trivial⟩) (Y := ⟨markedOne D, trivial⟩)
        (inertTo (markedQuad A B C D) (3 : Fin 4)))).IsEquivalence :=
    isEquivalence_prod'_four_of_pi' fun i : Fin 4 =>
      ((markedReading 𝔾).map ⟨markedQuad A B C D, trivial⟩
        (memberSingle ⟨markedQuad A B C D, trivial⟩ i)).obj ⟨inertTo (markedQuad A B C D) i⟩
  let e (Y : MarkedPointSurface.{w + 1})
      (p : markedTriple A B C ⟶ markedOne Y) (q : markedQuad A B C D ⟶ markedOne Y)
      (he : keepFirstThree A B C D ≫ p = q) :=
    ((markedReading 𝔾).mapComp (D := ⟨markedQuad A B C D, trivial⟩)
      (D' := ⟨markedTriple A B C, trivial⟩) (D'' := ⟨markedOne Y, trivial⟩)
      (keepFirstThree A B C D) p q he).symm
  let e₀ := e A (inertTo (markedTriple A B C) (0 : Fin 3))
    (inertTo (markedQuad A B C D) (0 : Fin 4)) (keepFirstThree_inertTo A B C D).1
  let e₁ := e B (inertTo (markedTriple A B C) (1 : Fin 3))
    (inertTo (markedQuad A B C D) (1 : Fin 4)) (keepFirstThree_inertTo A B C D).2.1
  @isEquivalence_prod'_of_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (NatIso.ofComponents (fun x => Iso.prod (e₀.app x) (e₁.app x))
      fun f => Prod.ext (e₀.hom.naturality f) (e₁.hom.naturality f))
    (e C (inertTo (markedTriple A B C) (2 : Fin 3))
      (inertTo (markedQuad A B C D) (2 : Fin 4)) (keepFirstThree_inertTo A B C D).2.2)
    (isEquivalence_triplePicks h hG A B C) this

/-- Four marked surfaces stand for pairs of the first three and the last. -/
def outerQuadPairing :
    (markedReading 𝔾).Pairing ⟨markedTriple A B C, trivial⟩ ⟨markedOne D, trivial⟩
      ⟨markedQuad A B C D, trivial⟩ where
  fst := keepFirstThree A B C D
  snd := inertTo (markedQuad A B C D) (3 : Fin 4)
  base_ext f g h₀ h₁ := inertTo_jointly_mono fun j => by
    have key : ∀ {Y : coveringClass.{w + 1}.Wide} {p : markedTriple A B C ⟶ Y}
        {q : markedQuad A B C D ⟶ Y}, keepFirstThree A B C D ≫ p = q → f ≫ q = g ≫ q := by
      rintro Y p q rfl
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ p) h₀
    fin_cases j
    exacts [key (keepFirstThree_inertTo A B C D).1, key (keepFirstThree_inertTo A B C D).2.1,
      key (keepFirstThree_inertTo A B C D).2.2, h₁]
  isEquivalence := isEquivalence_keepFirstThreePicks A B C D h hG

end FactorizationHomology.Bridge

end
