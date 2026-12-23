/-
Comparisons cancelled against comparisons.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Comparisons

/-!
# Cancelling comparisons

A comparison into values that compare along a fully faithful functor with others lifts along it,
and two comparisons of the same values give a comparison of their targets.

## Main definitions

* `DiscSystem.Comparison.lift`: the lifted comparison.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem.Comparison

universe uY uZ uA vA uE vE uF vF uG vG

variable {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {A : Type uA} [Category.{vA} A]
  {E : Type uE} [Category.{vE} E] {E' : Type uF} [Category.{vF} E'] {E'' : Type uG}
  [Category.{vG} E''] [MonoidalCategory A] {V : Value S A E} {O : Ops V}

section Lift

variable {V' : Value T A E'} {O' : Ops V'} {V'' : Value T A E''} {O'' : Ops V''}
  {φ : Map S T} {Φ : E ⥤ E'} {Ψ : E' ⥤ E''}
  (κ : Comparison O O'' φ (Φ ⋙ Ψ)) (κ' : Comparison O' O'' (Map.id T) Ψ)
  (hΨ : Ψ.FullyFaithful)

/-- The lifted isomorphism of values. -/
def liftIsoAt {r : ℕ} (e : S.Y r) (X : Fin r → A) :
    Φ.obj (V.obj e X) ≅ V'.obj (φ.toMap r e) X :=
  hΨ.preimageIso (κ.isoAt e X ≪≫ (κ'.isoAt (φ.toMap r e) X).symm)

omit [MonoidalCategory A] in
theorem lift_square {a b : E} {p q : E'} {z z' : E''} {i : Φ.obj a ≅ p} {j : Φ.obj b ≅ q}
    {f : a ⟶ b} {g : p ⟶ q} {u : Ψ.obj (Φ.obj a) ≅ z} {v : Ψ.obj (Φ.obj b) ≅ z'}
    {u' : Ψ.obj p ≅ z} {v' : Ψ.obj q ≅ z'} {h : z ⟶ z'} (hi : Ψ.map i.hom = u.hom ≫ u'.inv)
    (hj : Ψ.map j.hom = v.hom ≫ v'.inv) (e₁ : Ψ.map (Φ.map f) ≫ v.hom = u.hom ≫ h)
    (e₂ : Ψ.map g ≫ v'.hom = u'.hom ≫ h) (hΨ : Ψ.FullyFaithful) :
    Φ.map f ≫ j.hom = i.hom ≫ g := by
  refine hΨ.map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, hi, hj, Category.assoc, reassoc_of% e₁,
    ← cancel_mono v'.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, e₂, Iso.inv_hom_id_assoc]

theorem map_liftIsoAt {r : ℕ} (e : S.Y r) (X : Fin r → A) :
    Ψ.map (liftIsoAt κ κ' hΨ e X).hom = (κ.isoAt e X).hom ≫ (κ'.isoAt (φ.toMap r e) X).inv :=
  hΨ.map_preimage _

omit [MonoidalCategory A] in
/-- An isomorphism of values commutes with casts and maps of values. -/
theorem map_cast_comp {p q : ℕ} {z z' : T.Y p} {w : T.Y q} {X : Fin p → A} {Y : Fin q → A}
    (hz : z = z') (f' : V'.obj z' X ⟶ V'.obj w Y) (f'' : V''.obj z' X ⟶ V''.obj w Y)
    (a : ∀ z, Ψ.obj (V'.obj z X) ⟶ V''.obj z X) (b : Ψ.obj (V'.obj w Y) ⟶ V''.obj w Y)
    (h : Ψ.map f' ≫ b = a z' ≫ f'') :
    Ψ.map ((V'.cast hz rfl).hom ≫ f') ≫ b = a z ≫ (V''.cast hz rfl).hom ≫ f'' := by
  subst hz
  simp only [Value.cast, eqToIso_refl, Iso.refl_hom, Category.id_comp, h]

/-- The lifted comparison. -/
def lift : Comparison O O' φ Φ where
  app r := NatIso.ofComponents
    (fun e => NatIso.ofComponents (fun X => liftIsoAt κ κ' hΨ e.as X) fun {X Y} f =>
      lift_square (map_liftIsoAt κ κ' hΨ e.as X) (map_liftIsoAt κ κ' hΨ e.as Y)
        (((κ.app r).hom.app e).naturality f)
        (((κ'.app r).hom.app ⟨φ.toMap r e.as⟩).naturality f) hΨ)
    (by
      rintro ⟨e⟩ ⟨e'⟩ g
      obtain ⟨p⟩ := g
      refine NatTrans.ext (funext fun X => ?_)
      refine lift_square (map_liftIsoAt κ κ' hΨ e X) (map_liftIsoAt κ κ' hΨ e' X)
        (congr_app ((κ.app r).hom.naturality (X := ⟨e⟩) (Y := ⟨e'⟩)
          (Path.Homotopic.Quotient.mk p)) X) ?_ hΨ
      refine (congr_app ((κ'.app r).hom.naturality
        ((FundamentalGroupoid.map (φ.toMap r)).map (X := ⟨e⟩) (Y := ⟨e'⟩)
          (Path.Homotopic.Quotient.mk p))) X).trans (congrArg (_ ≫ ·) ?_)
      show ((FundamentalGroupoid.map ((Map.id T).toMap r) ⋙ V'' r).map _).app X = _
      exact congrArg (fun q => ((V'' r).map (X := ⟨φ.toMap r e⟩) (Y := ⟨φ.toMap r e'⟩)
        (Path.Homotopic.Quotient.mk q)).app X) (Path.ext rfl))
  relabel_comm τ e X := lift_square (map_liftIsoAt κ κ' hΨ _ _) (map_liftIsoAt κ κ' hΨ e X)
    (κ.relabel_comm τ e X) (map_cast_comp (φ.toMap_pre _ e) _ _
      (fun z => (κ'.isoAt z _).hom) _
      ((κ'.relabel_comm τ (φ.toMap _ e) X).trans (congrArg (_ ≫ ·) (Category.id_comp _)))) hΨ
  fuse_comm e X := lift_square (map_liftIsoAt κ κ' hΨ _ _) (map_liftIsoAt κ κ' hΨ e _)
    (κ.fuse_comm e X) (map_cast_comp (φ.toMap_pre _ e) _ _
      (fun z => (κ'.isoAt z _).hom) _
      ((κ'.fuse_comm (φ.toMap _ e) X).trans (congrArg (_ ≫ ·) (Category.id_comp _)))) hΨ
  unit_comm e X := lift_square (map_liftIsoAt κ κ' hΨ _ _) (map_liftIsoAt κ κ' hΨ e _)
    (κ.unit_comm e X) (map_cast_comp (φ.toMap_pre _ e) _ _
      (fun z => (κ'.isoAt z _).hom) _
      ((κ'.unit_comm (φ.toMap _ e) X).trans (congrArg (_ ≫ ·) (Category.id_comp _)))) hΨ

end Lift

section Cancel

variable {V' : Value S A E'} {O' : Ops V'} {V'' : Value T A E''} {O'' : Ops V''}
  {φ : Map S T} {Φ₁ : E ⥤ E'} {Φ₂ : E ⥤ E''} {Ψ : E' ⥤ E''}
  (κ₁ : Comparison O O' (Map.id S) Φ₁) (κ₂ : Comparison O O'' φ Φ₂) (η : Φ₁ ⋙ Ψ ≅ Φ₂)

end Cancel

end FactorizationHomology.Bridge.DiscSystem.Comparison

end
