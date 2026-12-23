/-
An evaluation for the moduli algebra moves along a comparison of factorization homologies.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Shift

/-!
# Moving the evaluation of a moduli algebra

An evaluation of an algebra `B` on the distinguished object for an action at a marked interval is
moved to another factorization homology of the same surface with an action at the same interval:
its category of values is equivalent, compatibly with both actions on the distinguished object.

* `FactorizationHomology.Bridge.Evaluates`: the three conditions on an evaluation, for a bare
  comparison at the marked interval.
* `FactorizationHomology.Bridge.exists_evaluates`: the evaluation moved.
-/

universe w v u uD uS

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace FactorizationHomology.Bridge

open Canon (BalancedBraided DiscValue DiscEmbeddings DiscConfiguration SurfaceOrientation
  MarkedInterval PresentableLinearCategory IsCocontinuousBilinear)

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S} {I : MarkedInterval o}
  {D D' : PresentableLinearCategory.{w, v, uD} k}
  {σ : Canon.DiscCocone k A D.carrier o} {τ : Canon.DiscCocone k A D'.carrier o}
  {act : A ⥤ D.carrier ⥤ D.carrier} {act' : A ⥤ D'.carrier ⥤ D'.carrier}

/-- The map `ev` makes `B` the algebra of internal endomorphisms of the distinguished object for
the comparison `T` at the marked interval. -/
def Evaluates (T : MarkedInterval.JoinCoconeIso I σ act) (B : Mon A)
    (ev : (act.obj B.X).obj σ.distinguished ⟶ σ.distinguished) : Prop :=
  (∀ c : A, Function.Bijective fun g : c ⟶ B.X => (act.map g).app σ.distinguished ≫ ev) ∧
    (act.map η[B.X]).app σ.distinguished ≫ ev = T.unitIso.hom ∧
    (act.map μ[B.X]).app σ.distinguished ≫ ev =
      (T.tensorIso B.X B.X).inv ≫ (act.obj B.X).map ev ≫ ev

/-- An evaluation of a boundary action evaluates. -/
theorem evaluates_of_isEvaluation {T : MarkedInterval.BoundaryAction I σ} {B : Mon A}
    {ev : (T.act.obj B.X).obj σ.distinguished ⟶ σ.distinguished} (h : T.IsEvaluation B ev) :
    Evaluates T.insertion B ev :=
  h

theorem markedValue_natural (T : MarkedInterval.JoinCoconeIso I σ act) {a b : A} (g : a ⟶ b) :
    (act.map g).app σ.distinguished ≫ (T.markedValue b).hom =
      (T.markedValue a).hom ≫ ((σ.value 1).obj ⟨I.disc⟩).map
        (((Canon.DiscTuple.prepend A 0).map g).app Fin.elim0) := by
  have h : (act.map g).app σ.distinguished ≫
      (T.comparisonAt (DiscEmbeddings.empty o) b Fin.elim0).hom =
    (T.comparisonAt (DiscEmbeddings.empty o) a Fin.elim0).hom ≫
      ((σ.value 1).obj ⟨I.join 0 (DiscEmbeddings.empty o)⟩).map
        (((Canon.DiscTuple.prepend A 0).map g).app Fin.elim0) :=
    congrArg (fun t => (t.app ⟨DiscEmbeddings.empty o⟩).app Fin.elim0)
      ((T.comparison 0).hom.naturality g)
  show _ ≫ _ ≫ _ = (_ ≫ _) ≫ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (σ.value.cast_natural (I.join_zero_discs _) _)

section Carry

variable (Φ : D' ⟶ D) (f : ((τ.postcompFunctor D).obj Φ).Hom σ)

theorem carry_symm {r₀ r₁ : ℕ} {e₀ : DiscEmbeddings o r₀} {e₁ : DiscEmbeddings o r₁}
    {X₀ : Fin r₀ → A} {X₁ : Fin r₁ → A} {M' : τ.value.obj e₀ X₀ ≅ τ.value.obj e₁ X₁}
    {M : σ.value.obj e₀ X₀ ≅ σ.value.obj e₁ X₁}
    (hM : Φ.functor.map M'.hom ≫ (carryAt Φ f e₁ X₁).hom = (carryAt Φ f e₀ X₀).hom ≫ M.hom) :
    Φ.functor.map M'.symm.hom ≫ (carryAt Φ f e₀ X₀).hom =
      (carryAt Φ f e₁ X₁).hom ≫ M.symm.hom := by
  rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_comp_inv, Category.assoc, ← hM, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

theorem carry_transport {r : ℕ} {e e' : DiscEmbeddings o r} (p : Path e e') (X : Fin r → A) :
    Φ.functor.map (τ.value.transport p X).hom ≫ (carryAt Φ f e' X).hom =
      (carryAt Φ f e X).hom ≫ (σ.value.transport p X).hom :=
  congrArg (fun t => t.app X) ((f.iso r).hom.naturality
    (X := FundamentalGroupoid.mk e) (Y := ⟨e'⟩) (Path.Homotopic.Quotient.mk p))

end Carry

section Abstract

universe v₁ u₁ u₂

variable {E : Type u₁} {E' : Type u₂} [Category.{v₁} E] [Category.{v₁} E'] (F : E' ⥤ E)
  (G : E ⥤ E) (G' : E' ⥤ E')

/-- The marked value across a comparison. -/
theorem marked_across {x : E'} {u : E} {y z : E'} {v w : E} {ω : F.obj x ≅ u}
    {p : F.obj (G'.obj x) ⟶ G.obj (F.obj x)} {c' : G'.obj x ⟶ y} {fy : F.obj y ⟶ v}
    {c : G.obj u ≅ v} {cst' : y ⟶ z} {cst : v ⟶ w} {fz : F.obj z ⟶ w}
    (hp : p = F.map c' ≫ fy ≫ c.inv ≫ G.map ω.inv) (hcst : F.map cst' ≫ fz = fy ≫ cst) :
    (p ≫ G.map ω.hom) ≫ c.hom ≫ cst = F.map (c' ≫ cst') ≫ fz := by
  simp only [hp, Category.assoc, Functor.map_comp, hcst]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id]
  simp

/-- Naturality read through marked values. -/
theorem natural_across {x₁ x₂ y₁ y₂ : E'} {u₁ u₂ v₁ v₂ : E} {χ₁ : F.obj x₁ ⟶ u₁}
    {χ₂ : F.obj x₂ ⟶ u₂} {m₁ : u₁ ⟶ v₁} {m₂ : u₂ ≅ v₂} {m₁' : x₁ ⟶ y₁} {m₂' : x₂ ⟶ y₂}
    {g₁ : F.obj y₁ ⟶ v₁} {g₂ : F.obj y₂ ⟶ v₂} {n' : x₁ ⟶ x₂} {n : u₁ ⟶ u₂} {M' : y₁ ⟶ y₂}
    {M : v₁ ⟶ v₂} (h₁ : χ₁ ≫ m₁ = F.map m₁' ≫ g₁) (h₂ : χ₂ ≫ m₂.hom = F.map m₂' ≫ g₂)
    (hn' : n' ≫ m₂' = m₁' ≫ M') (hn : n ≫ m₂.hom = m₁ ≫ M)
    (hM : F.map M' ≫ g₂ = g₁ ≫ M) : F.map n' ≫ χ₂ = χ₁ ≫ n := by
  rw [← cancel_mono m₂.hom, Category.assoc, Category.assoc, h₂, hn, reassoc_of% h₁,
    ← Functor.map_comp_assoc, hn', Functor.map_comp_assoc, hM]

/-- Associativity of a row of five. -/
theorem comp_assoc₅ {x₀ x₁ x₂ x₃ x₄ x₅ : E} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂) (c : x₂ ⟶ x₃)
    (d : x₃ ⟶ x₄) (e : x₄ ⟶ x₅) : a ≫ b ≫ c ≫ d ≫ e = (a ≫ b ≫ c ≫ d) ≫ e := by
  simp only [Category.assoc]

/-- Associativity at the marked interval across a comparison. -/
theorem tensor_across {x₁ y₁ y₂ y₃ x₃ : E'} {u₁ v₁ v₂ v₃ u₃ : E} {χ₁ : F.obj x₁ ⟶ u₁}
    {χ₃ : F.obj x₃ ⟶ u₃} {m₁' : x₁ ⟶ y₁} {m₁ : u₁ ⟶ v₁} {g₁ : F.obj y₁ ⟶ v₁}
    {c' : G'.obj y₁ ⟶ y₂} {c : G.obj v₁ ⟶ v₂} {g₂ : F.obj y₂ ⟶ v₂} {R' : y₂ ⟶ y₃} {R : v₂ ⟶ v₃}
    {g₃ : F.obj y₃ ⟶ v₃} {m₃' : x₃ ≅ y₃} {m₃ : u₃ ≅ v₃} (ψ : G' ⋙ F ⟶ F ⋙ G)
    (hc : ψ.app y₁ ≫ G.map g₁ ≫ c = F.map c' ≫ g₂) (h₁ : χ₁ ≫ m₁ = F.map m₁' ≫ g₁)
    (h₃ : χ₃ ≫ m₃.hom = F.map m₃'.hom ≫ g₃) (hR : F.map R' ≫ g₃ = g₂ ≫ R) {Q' : y₂ ⟶ x₃}
    {Q : v₂ ⟶ u₃} (hQ' : Q' = R' ≫ m₃'.inv) (hQ : Q = R ≫ m₃.inv) :
    F.map (G'.map m₁' ≫ c' ≫ Q') ≫ χ₃ = ψ.app x₁ ≫ G.map χ₁ ≫ G.map m₁ ≫ c ≫ Q := by
  subst hQ' hQ
  have hn : F.map (G'.map m₁') ≫ ψ.app y₁ = ψ.app x₁ ≫ G.map (F.map m₁') := ψ.naturality m₁'
  have h₃' : F.map m₃'.inv ≫ χ₃ = g₃ ≫ m₃.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, h₃, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [Functor.map_comp, Category.assoc]
  rw [h₃', reassoc_of% hR, ← reassoc_of% hc, reassoc_of% hn, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, h₁]

/-- The unit law of an evaluation across a comparison. -/
theorem unit_across {x₁ y z x : E'} {u₁ v u : E} {ω : F.obj x ≅ u} {χ₁ : F.obj x₁ ⟶ u₁}
    {m' : x₁ ⟶ y} {m : u₁ ⟶ v} {g : F.obj y ⟶ v} {R' : y ⟶ z} {R : v ⟶ u} {e : z ⟶ x}
    {t' : x₁ ⟶ x} {t : u₁ ⟶ u} (ht' : t' = m' ≫ R' ≫ e) (ht : t = m ≫ R)
    (h₁ : χ₁ ≫ m = F.map m' ≫ g) (hR : F.map (R' ≫ e) ≫ ω.hom = g ≫ R) :
    χ₁ ≫ t ≫ ω.inv = F.map t' := by
  rw [ht, ht', Category.assoc, reassoc_of% h₁, ← reassoc_of% hR, Iso.hom_inv_id, Category.comp_id,
    ← Functor.map_comp]

/-- The product law of an evaluation across a comparison. -/
theorem mul_across {x xB xBB : E'} {u : E} {ω : F.obj x ≅ u} {uBB : E}
    {χB : F.obj xB ≅ G.obj u} {χBB : F.obj xBB ⟶ uBB} {ev : G.obj u ⟶ u} {ev' : xB ⟶ x}
    {n' : xBB ⟶ xB} {n : uBB ⟶ G.obj u} {t' : G'.obj xB ≅ xBB} {t : G.obj (G.obj u) ≅ uBB}
    (ψ : G' ⋙ F ⟶ F ⋙ G) (hev' : F.map ev' = χB.hom ≫ ev ≫ ω.inv)
    (hn : F.map n' ≫ χB.hom = χBB ≫ n) (hmul : n ≫ ev = t.inv ≫ G.map ev ≫ ev)
    (ht : F.map t'.hom ≫ χBB = ψ.app xB ≫ G.map χB.hom ≫ t.hom) :
    F.map (n' ≫ ev') = F.map t'.inv ≫ ψ.app xB ≫ G.map (χB.hom ≫ ev) ≫ ev ≫ ω.inv := by
  have ht' : χBB ≫ t.inv = F.map t'.inv ≫ ψ.app xB ≫ G.map χB.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ← ht, ← Functor.map_comp_assoc,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [Functor.map_comp, hev', reassoc_of% hn, reassoc_of% hmul, reassoc_of% ht', Functor.map_comp,
    Category.assoc]

/-- Evaluating after acting, across a comparison. -/
theorem act_evaluation_across {x xB : E'} {u : E} {ω : F.obj x ≅ u} {χ : F.obj (G'.obj x) ⟶ G.obj u}
    {χ' : F.obj xB ⟶ G.obj u} {ev : G.obj u ⟶ u} {ev' : xB ⟶ x} (ψ : G' ⋙ F ⟶ F ⋙ G)
    (hev' : F.map ev' = χ' ≫ ev ≫ ω.inv) (hχ : χ = ψ.app x ≫ G.map ω.hom) :
    F.map (G'.map ev') ≫ χ = ψ.app xB ≫ G.map (χ' ≫ ev) := by
  have hn : F.map (G'.map ev') ≫ ψ.app x = ψ.app xB ≫ G.map (F.map ev') := ψ.naturality ev'
  rw [hχ, reassoc_of% hn, ← Functor.map_comp, hev']
  simp

end Abstract

variable (T : MarkedInterval.JoinCoconeIso I σ act) (T' : MarkedInterval.JoinCoconeIso I τ act')

/-- An evaluation moves to another factorization homology with an action at the same interval. -/
theorem exists_evaluates (Φ : D' ⟶ D) [Φ.functor.Full] [Φ.functor.Faithful]
    (f : ((τ.postcompFunctor D).obj Φ).Hom σ) (hτ : τ.IsFactorizationHomology)
    (hc : IsCocontinuousBilinear k act) (hc' : IsCocontinuousBilinear k act') (B : Mon A)
    (ev : (act.obj B.X).obj σ.distinguished ⟶ σ.distinguished) (hev : Evaluates T B ev) :
    ∃ ev', Evaluates T' B ev' := by
  choose ψ hψ using fun a => exists_commutation T T' Φ f hτ hc hc' a
  let ω : Φ.functor.obj τ.distinguished ≅ σ.distinguished :=
    carryAt Φ f (DiscEmbeddings.empty o) Fin.elim0
  let χ : ∀ a, Φ.functor.obj ((act'.obj a).obj τ.distinguished) ≅
      (act.obj a).obj σ.distinguished :=
    fun a => (ψ a).app τ.distinguished ≪≫ (act.obj a).mapIso ω
  have hχ : ∀ a, (χ a).hom ≫ (T.markedValue a).hom =
      Φ.functor.map (T'.markedValue a).hom ≫
        (carryAt Φ f I.disc (Fin.cons a Fin.elim0)).hom := fun a =>
    marked_across Φ.functor (act.obj a) (act'.obj a) (hψ a _ _) (carry_cast Φ f _ _)
  have hnat : ∀ {a b : A} (g : a ⟶ b), Φ.functor.map ((act'.map g).app τ.distinguished) ≫
      (χ b).hom = (χ a).hom ≫ (act.map g).app σ.distinguished := fun {a b} g =>
    natural_across Φ.functor (hχ a) (hχ b) (markedValue_natural T' g) (markedValue_natural T g)
      (homAt_natural f I.disc _)
  have htensor : ∀ a b, Φ.functor.map (T'.tensorIso a b).hom ≫ (χ (a ⊗ b)).hom =
      (ψ b).hom.app ((act'.obj a).obj τ.distinguished) ≫ (act.obj b).map (χ a).hom ≫
        (T.tensorIso a b).hom := fun a b => by
    have hc₁ : (ψ b).hom.app (τ.value.obj I.disc (Fin.cons a Fin.elim0)) ≫
        (act.obj b).map (carryAt Φ f I.disc (Fin.cons a Fin.elim0)).hom ≫
          (T.comparisonAt I.disc b (Fin.cons a Fin.elim0)).hom =
        Φ.functor.map (T'.comparisonAt I.disc b (Fin.cons a Fin.elim0)).hom ≫
          (carryAt Φ f (I.join 1 I.disc) (Fin.cons b (Fin.cons a Fin.elim0))).hom := by
      rw [hψ]
      simp only [shiftAt, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
      refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_) |>.trans (congrArg (_ ≫ ·) (Category.comp_id _))
      rw [← Functor.map_comp_assoc]
      simp
    have hR : Φ.functor.map ((DiscValue.relabelAt (τ.relabel (Canon.swapFirst 0)) _
          (Fin.cons b (Fin.cons a Fin.elim0))).symm ≪≫
        τ.value.cast rfl (Canon.DiscTuple.cons_swapFirst a b Fin.elim0).symm ≪≫
        (τ.value.transport I.motion _).symm ≪≫
        DiscValue.fuseAt τ.fuse I.disc (Fin.cons a (Fin.cons b Fin.elim0))).hom ≫
          (carryAt Φ f I.disc _).hom =
      (carryAt Φ f (I.join 1 I.disc) (Fin.cons b (Fin.cons a Fin.elim0))).hom ≫
        ((DiscValue.relabelAt (σ.relabel (Canon.swapFirst 0)) _
          (Fin.cons b (Fin.cons a Fin.elim0))).symm ≪≫
        σ.value.cast rfl (Canon.DiscTuple.cons_swapFirst a b Fin.elim0).symm ≪≫
        (σ.value.transport I.motion _).symm ≪≫
        DiscValue.fuseAt σ.fuse I.disc (Fin.cons a (Fin.cons b Fin.elim0))).hom :=
      carry_comp Φ f (carry_symm Φ f (homAt_relabel f _ _ _)) (carry_comp Φ f
        (carry_cast Φ f _ _) (carry_comp Φ f (carry_symm Φ f (carry_transport Φ f I.motion _))
          (homAt_fuse f _ _)))
    exact tensor_across Φ.functor (act.obj b) (act'.obj b) (ψ b).hom hc₁ (hχ a) (hχ (a ⊗ b)) hR
      (comp_assoc₅ _ _ _ _ _) (comp_assoc₅ _ _ _ _ _)
  let ev' := Φ.functor.preimage ((χ B.X).hom ≫ ev ≫ ω.inv)
  have hev' : Φ.functor.map ev' = (χ B.X).hom ≫ ev ≫ ω.inv := Φ.functor.map_preimage _
  obtain ⟨hbij, hunit, hmul⟩ := hev
  refine ⟨ev', fun c => ?_, ?_, ?_⟩
  · let E : ((act.obj c).obj σ.distinguished ⟶ σ.distinguished) ≃
        ((act'.obj c).obj τ.distinguished ⟶ τ.distinguished) :=
      ((χ c).homCongr ω).symm.trans (Functor.FullyFaithful.ofFullyFaithful Φ.functor).homEquiv.symm
    convert E.bijective.comp (hbij c) using 1
    funext g
    refine Φ.functor.map_injective ?_
    rw [Functor.map_comp, hev', reassoc_of% (hnat g)]
    simp [E, Functor.FullyFaithful.homEquiv]
  · refine Φ.functor.map_injective ?_
    rw [Functor.map_comp, hev']
    refine ((reassoc_of% (hnat η[B.X])) _).trans ((congrArg (_ ≫ ·) ?_).trans
      (unit_across Φ.functor (t := T.unitIso.hom) rfl rfl (hχ (𝟙_ A))
        (carry_comp Φ f (carry_symm Φ f (homAt_unit f _ _)) (carry_cast Φ f _ _))))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ω.inv) hunit)
  · refine Φ.functor.map_injective ?_
    have hstep : Φ.functor.map ((act'.obj B.X).map ev') ≫ (χ B.X).hom =
        (ψ B.X).hom.app ((act'.obj B.X).obj τ.distinguished) ≫
          (act.obj B.X).map ((χ B.X).hom ≫ ev) :=
      act_evaluation_across Φ.functor (act.obj B.X) (act'.obj B.X) (ψ B.X).hom hev' rfl
    refine (mul_across Φ.functor (act.obj B.X) (act'.obj B.X) (ψ B.X).hom hev' (hnat μ[B.X])
      hmul (htensor B.X B.X)).trans ?_
    refine Eq.trans ?_ (Φ.functor.map_comp _ _).symm
    refine congrArg (_ ≫ ·) ?_
    refine Eq.trans ?_ (Φ.functor.map_comp _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hev'.symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hstep.symm).trans (Category.assoc _ _ _))

end FactorizationHomology.Bridge
