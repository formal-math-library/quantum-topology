import Canon.CobordismSingularities.Collar.Proofs.EmptyLink
import Canon.CobordismSingularities.Collar.Proofs.Phi
import Canon.CobordismSingularities.Collar.Proofs.Source
import Canon.CobordismSingularities.Collar.Proofs.StratumMap
import Canon.CobordismSingularities.Evaluation
import Canon.CobordismSingularities.Proofs.Excision.Export

/-!
# The square of the collars and the pairs

For each label of the greatest codimension the product with the link maps the source of the collar
square, the framed bordisms among the bordisms with free boundary with exact collar and supported
wall, to the bordisms of the shorter datum and of the datum.  Encode these into a subdiagram `U`
of a subdiagram `W`, by maps that a target sees as equivalences.  When at each label the encoded
products are a model of the inclusion of `U ⊓ V x` in a part `V x`, `U` with all these parts is an
equivalence into `W`, and two cells of the source, seen as equivalences, go to the link and to the
cone, then the functors out of the bordisms of the datum are the pairs of a functor on the shorter
datum and values at the cones.  For a link that is not empty the maps of the model are
equivalences; for an empty link the model is the collapsed square, moved along equivalences.

## Main definitions

* `CobordismSingularities.Collar.IsLabelModel`: encoded products as a model of one part.
* `CobordismSingularities.Collar.sourcePhi`: the product on the source.

## Main results

* `CobordismSingularities.Collar.isLabelModel_of_isEquivFor`: models by equivalences.
* `CobordismSingularities.Collar.isLabelModel_of_factor`: models through an encoded pair, from
  the equation in `W` alone.
* `CobordismSingularities.Collar.isCocartesianFor_of_collapsed`: the square of an empty link.
* `CobordismSingularities.Collar.isCocartesianFor_encoded`: the square of all labels.
* `CobordismSingularities.Collar.isLabelModel_of_isEmptyLink`: the model at an empty link.
* `CobordismSingularities.Collar.cellNat_eq_comp`: a cell that is the image of a lifted one.
* `CobordismSingularities.Collar.isWeakEquivalence_evalPairs`: functors are pairs.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Test (collaredSub supportedSub)

noncomputable section

namespace CobordismSingularities.Collar

section Label

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {P Q E M P' Q' : Diagram N}
  {u : P ⟶ E} {l : P ⟶ Q} {k : E ⟶ M} {v : Q ⟶ M} {α : E ⟶ P'} {β : M ⟶ Q'} {j : P' ⟶ Q'}

/-- **The square of an empty link.**  A collapsed square is moved along equivalences of its
collapsed side. -/
theorem isCocartesianFor_of_collapsed (h : IsCocartesianFor C u l k v)
    (hα : IsEquivFor C α) (hβ : IsEquivFor C β) (w' : α ≫ j = k ≫ β) :
    IsCocartesianFor C (u ≫ α) l j (v ≫ β) :=
  h.paste w' ((isCocartesianFor_iff_bottom hα w').2 hβ)

end Label

section All

open Excision (isCocartesianFor_encode)

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {F A B : Diagram N} {J : Type}
  {U W : Sub F}

/-- The maps `φ : P ⟶ B` and `ψ : Q ⟶ A`, encoded by `g` and `f`, factor through `U ⊓ V` and `V`
and form with `l : P ⟶ Q` a model of the inclusion of the first part in the second. -/
def IsLabelModel (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) (g : B ⟶ U.toDiagram)
    (f : A ⟶ W.toDiagram) {V : Sub F} (hV : V ≤ W) {P Q : Diagram N} (φ : P ⟶ B) (ψ : Q ⟶ A)
    (l : P ⟶ Q) : Prop :=
  ∃ (p : P ⟶ (Sub.inter U V).toDiagram) (q : Q ⟶ V.toDiagram),
    φ ≫ g = p ≫ Sub.homOfLE (Sub.inter_le_left U V) ∧ ψ ≫ f = q ≫ Sub.homOfLE hV ∧
      IsCocartesianFor C p l (Sub.homOfLE (Sub.inter_le_right U V)) q

variable {g : B ⟶ U.toDiagram} {f : A ⟶ W.toDiagram} {ι : B ⟶ A} {hU : U ≤ W}
  (wι : ι ≫ f = g ≫ Sub.homOfLE hU)

include wι in
/-- The encoded maps into the parts commute with the inclusions. -/
theorem comp_homOfLE_eq {V : Sub F} {hV : V ≤ W} {P Q : Diagram N} {φ : P ⟶ B} {ψ : Q ⟶ A}
    {l : P ⟶ Q} (wφ : φ ≫ ι = l ≫ ψ) {p : P ⟶ (Sub.inter U V).toDiagram} {q : Q ⟶ V.toDiagram}
    (hp : φ ≫ g = p ≫ Sub.homOfLE (Sub.inter_le_left U V))
    (hq : ψ ≫ f = q ≫ Sub.homOfLE hV) :
    p ≫ Sub.homOfLE (Sub.inter_le_right U V) = l ≫ q := by
  refine (cancel_mono (Sub.homOfLE hV)).1 ?_
  rw [Category.assoc, Category.assoc, ← hq, ← Category.assoc l, ← wφ, Category.assoc, wι,
    ← Category.assoc φ, hp, Category.assoc, Sub.homOfLE_comp, Sub.homOfLE_comp]

include wι in
/-- Maps that the target sees as equivalences are a model. -/
theorem isLabelModel_of_isEquivFor {V : Sub F} {hV : V ≤ W} {P Q : Diagram N} {φ : P ⟶ B}
    {ψ : Q ⟶ A} {l : P ⟶ Q} (wφ : φ ≫ ι = l ≫ ψ) {p : P ⟶ (Sub.inter U V).toDiagram}
    {q : Q ⟶ V.toDiagram} (hp : φ ≫ g = p ≫ Sub.homOfLE (Sub.inter_le_left U V))
    (hq : ψ ≫ f = q ≫ Sub.homOfLE hV) (ep : IsEquivFor C p) (eq : IsEquivFor C q) :
    IsLabelModel C g f hV φ ψ l :=
  ⟨p, q, hp, hq,
    Excision.isCocartesianFor_models_of_isEquivFor ep eq (comp_homOfLE_eq wι wφ hp hq)⟩

include wι in
/-- **Models through a model.**  When the maps are, after encoding, equivalences into an encoded
pair followed by equivalences onto the parts, they are a model: it is enough to know this for the
maps into `W`. -/
theorem isLabelModel_of_factor {V : Sub F} {hV : V ≤ W} {P Q : Diagram N}
    {φ : P ⟶ B} {ψ : Q ⟶ A} {l : P ⟶ Q} (wφ : φ ≫ ι = l ≫ ψ)
    {B₀ A₀ F₀ : Diagram N} {ι₀ : B₀ ⟶ A₀} {U₀ W₀ : Sub F₀} {hU₀ : U₀ ≤ W₀}
    {a₀ : P ⟶ B₀} {a₁ : Q ⟶ A₀} (wa : a₀ ≫ ι₀ = l ≫ a₁) (ha₀ : IsEquivFor C a₀)
    (ha₁ : IsEquivFor C a₁) {g₀ : B₀ ⟶ U₀.toDiagram} {f₀ : A₀ ⟶ W₀.toDiagram}
    (w₀ : ι₀ ≫ f₀ = g₀ ≫ Sub.homOfLE hU₀) (hg₀ : IsEquivFor C g₀) (hf₀ : IsEquivFor C f₀)
    {r₀ : U₀.toDiagram ⟶ (Sub.inter U V).toDiagram} {r₁ : W₀.toDiagram ⟶ V.toDiagram}
    (wr : r₀ ≫ Sub.homOfLE (Sub.inter_le_right U V) = Sub.homOfLE hU₀ ≫ r₁)
    (hr₀ : IsEquivFor C r₀) (hr₁ : IsEquivFor C r₁)
    (hq : ψ ≫ f = (a₁ ≫ f₀ ≫ r₁) ≫ Sub.homOfLE hV) : IsLabelModel C g f hV φ ψ l := by
  refine isLabelModel_of_isEquivFor wι wφ ?_ hq (ha₀.comp (hg₀.comp hr₀))
    (ha₁.comp (hf₀.comp hr₁))
  refine (cancel_mono (Sub.homOfLE hU)).1 ?_
  calc (φ ≫ g) ≫ Sub.homOfLE hU = (φ ≫ ι) ≫ f := by rw [Category.assoc, ← wι, Category.assoc]
    _ = (l ≫ a₁) ≫ f₀ ≫ r₁ ≫ Sub.homOfLE hV := by rw [wφ, Category.assoc, hq]; simp
    _ = (a₀ ≫ g₀ ≫ r₀) ≫ Sub.homOfLE (Sub.inter_le_right U V) ≫ Sub.homOfLE hV := by
      rw [← wa]
      simp only [Category.assoc]
      rw [reassoc_of% w₀, reassoc_of% wr]
    _ = _ := by
      simp only [Category.assoc, Sub.homOfLE_comp]

variable {V : J → Sub F} {P Q : J → Diagram N} {l : ∀ x, P x ⟶ Q x} {φ : ∀ x, P x ⟶ B}
  {ψ : ∀ x, Q x ⟶ A}

/-- **The square of all labels.** -/
theorem isCocartesianFor_encoded (hC : IsTarget C)
    (hmeet : ∀ x y, x ≠ y → Sub.inter (V x) (V y) ≤ U) (hW : attached U V ≤ W)
    (he : IsEquivFor C (Sub.homOfLE hW))
    (wι : ι ≫ f = g ≫ Sub.homOfLE ((le_attached U V).trans hW))
    (wφ : ∀ x, φ x ≫ ι = l x ≫ ψ x)
    (h : ∀ x, IsLabelModel C g f ((part_le_attached U V x).trans hW) (φ x) (ψ x) (l x)) :
    IsCocartesianFor C (sigmaDesc fun x => φ x ≫ g) (sigmaMap l)
      (Sub.homOfLE ((le_attached U V).trans hW)) (sigmaDesc fun x => ψ x ≫ f) := by
  choose p q hp hq h' using h
  have hid : ∀ X : Diagram N, IsEquivFor C (𝟙 X) := fun X =>
    .of_isLocal (isLocal_of_isIso _) hC
  exact isCocartesianFor_encode (gU := 𝟙 U.toDiagram) (gW := 𝟙 W.toDiagram) hC hmeet hW he
    (fun x => comp_homOfLE_eq wι (wφ x) (hp x) (hq x)) h' (hid _) (hid _) (by simp)
    (fun x => by simp [hp x]) (fun x => by simp [hq x])

end All

section Cells

variable {n : ℕ} {c : Fin n → SimplexCategory} {B : UnitPart c} {F : Diagram n}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- A cell of a `Γ`-object that is the image of a lifted cell has the lifted map followed by the
map. -/
theorem cellNat_eq_comp (S : Sub F) (p₀ : (B.trivialCells F : SSet.{0}) _⦋0⦌) (h : S.Mem p₀.1)
    (ψ : S.toDiagram ⟶ Functor.uncurry.obj A) {p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌}
    (hp : B.IsTrivialOn p)
    (e : (ψ.app (topIndex c)).app (op ⦋0⦌) (UnitPart.subVertex S p₀ h).1 = p) :
    B.cellNat p hp =
      B.cellHom (UnitPart.subVertex S p₀ h).1 (UnitPart.subVertex S p₀ h).2 ≫ ψ :=
  (UnitPart.cellNat_eq_cellHom p hp (UnitPart.mem_trivialCells_of_isTrivialOn hp)).trans
    (UnitPart.cellHom_comp _ _ ψ _ e).symm

end Cells

section Datum

variable {n k : ℕ} {X : SingularityDatum n (k + 1)}

/-- The product with the link at a label on the source. -/
abbrev sourcePhi {x : X.Label (Fin.last (k + 1))} (h : IsProductLabel X x) :
    (sourceSub (n - (k + 1)) n).toDiagram ⟶ Functor.uncurry.obj X.bord :=
  Sub.homOfLE (show sourceSub (n - (k + 1)) n ≤ collaredSub (n - (k + 1)) n from
    Sub.inter_le_left _ _) ≫ phi h

/-- The inclusion of the framed bordisms into the source commutes with the products. -/
theorem phiBelow_comp_inclusion {x : X.Label (Fin.last (k + 1))} (h : IsProductLabel X x) :
    phiBelow h ≫ Functor.uncurry.map X.inclusion = toSource (n - (k + 1)) n ≫ sourcePhi h :=
  phiBelow_inclusion h

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {F : Diagram n} {U W : Sub F}
  {g : Functor.uncurry.obj X.below.bord ⟶ U.toDiagram}
  {f : Functor.uncurry.obj X.bord ⟶ W.toDiagram}

/-- **The model at an empty link**: the collapsed square of the walls, moved along equivalences
of the empty bordisms and of the stratum. -/
theorem isLabelModel_of_isEmptyLink {x : X.Label (Fin.last (k + 1))} {V : Sub F} {hV : V ≤ W}
    (hE : IsEmptyLink X x) (h : IsProductLabel X x)
    (hsq : IsCocartesianFor C (toEmptyTuples (n - (k + 1)) n) (toSource (n - (k + 1)) n)
      (emptyTuples (n - (k + 1)) n).ι
      ((sourceSub (n - (k + 1)) n).ι ≫ wallMap (n - (k + 1)) n))
    {α : (emptyTuples (n - (k + 1)) n).toDiagram ⟶ (Sub.inter U V).toDiagram}
    {β : Functor.uncurry.obj (PBordFrGamma (n - (k + 1)) n) ⟶ V.toDiagram}
    (hα : IsEquivFor C α) (hβ : IsEquivFor C β)
    (w : α ≫ Sub.homOfLE (Sub.inter_le_right U V) = (emptyTuples (n - (k + 1)) n).ι ≫ β)
    (hp : phiBelow h ≫ g =
      (toEmptyTuples (n - (k + 1)) n ≫ α) ≫ Sub.homOfLE (Sub.inter_le_left U V))
    (hβf : stratumMap hE ≫ f = β ≫ Sub.homOfLE hV) :
    IsLabelModel C g f hV (phiBelow h) (sourcePhi h) (toSource (n - (k + 1)) n) :=
  ⟨toEmptyTuples (n - (k + 1)) n ≫ α,
    ((sourceSub (n - (k + 1)) n).ι ≫ wallMap (n - (k + 1)) n) ≫ β, hp,
    (congrArg (fun φ => (Sub.homOfLE _ ≫ φ) ≫ f) (phi_eq_wallMap_stratumMap hE h)).trans
      (congrArg (((sourceSub (n - (k + 1)) n).ι ≫ wallMap (n - (k + 1)) n) ≫ ·) hβf),
    isCocartesianFor_of_collapsed hsq hα hβ w⟩

variable {V : X.Label (Fin.last (k + 1)) → Sub F}
  {e : (((PBordFrGamma (n - (k + 1) + 1) n).obj (1 : ℕ)).obj (op (morphismIndex n k))) _⦋0⦌}
  {q : (((PBordFrBdryGamma (n - (k + 1)) n).obj (1 : ℕ)).obj
    (op (morphismIndex n (k + 1)))) _⦋0⦌}
  {he' : (UnitPart.looped X.coneDirection.val (morphismIndex n k)).IsTrivialOn e}
  {hq : (UnitPart.outOfUnit X.coneDirection (morphismIndex n (k + 1))).IsTrivialOn q}
  {hqS : (sourceSub (n - (k + 1)) n).Mem (d := topIndex (morphismIndex n (k + 1))) (l := op ⦋0⦌) q}

/-- **Functors are pairs**: the square of all labels in an encoding, with the cells of the source
that go to the links and the cones. -/
theorem isWeakEquivalence_evalPairs (hC : IsTarget C) (hlabel : ∀ x, IsProductLabel X x)
    (hg : IsEquivFor C g) (hf : IsEquivFor C f)
    (hmeet : ∀ x y, x ≠ y → Sub.inter (V x) (V y) ≤ U) (hW : attached U V ≤ W)
    (he : IsEquivFor C (Sub.homOfLE hW))
    (wι : Functor.uncurry.map X.inclusion ≫ f = g ≫ Sub.homOfLE ((le_attached U V).trans hW))
    (h : ∀ x, IsLabelModel C g f ((part_le_attached U V x).trans hW) (phiBelow (hlabel x))
      (sourcePhi (hlabel x)) (toSource (n - (k + 1)) n))
    (hc : IsEquivFor C ((UnitPart.looped X.coneDirection.val (morphismIndex n k)).cellNat e he'))
    (hb : IsEquivFor C
      ((UnitPart.outOfUnit X.coneDirection (morphismIndex n (k + 1))).cellNat q hq))
    (wl : targetCells X.coneDirection ≫
        (UnitPart.outOfUnit X.coneDirection (morphismIndex n (k + 1))).cellNat q hq =
      (UnitPart.looped X.coneDirection.val (morphismIndex n k)).cellNat e he' ≫
        Functor.uncurry.map (PBordFrBdryGamma.inclusion (n - (k + 1)) n))
    (hlink : ∀ x, ((phiBelow (hlabel x)).app (topIndex (morphismIndex n k))).app (op ⦋0⦌) e =
      X.linkObject x)
    (hcone : ∀ x, ((sourcePhi (hlabel x)).app (topIndex (morphismIndex n (k + 1)))).app (op ⦋0⦌)
      (UnitPart.subVertex (sourceSub (n - (k + 1)) n) (UnitPart.trivialVertex hq) hqS).1 =
        X.cone x) :
    IsWeakEquivalence (X.evalPairs C) :=
  isWeakEquivalence_lift_evalCells_of_image_eq (hp := X.isTrivialOn_cone)
    (hq := X.isTrivialOn_linkObject) (fun x => (X.target_cone x).symm) hC
    (φ := fun x => phiBelow (hlabel x) ≫ g) (ψ := fun x => sourcePhi (hlabel x) ≫ f)
    (l' := fun _ => toSource (n - (k + 1)) n)
    (fun x => by
      rw [← Category.assoc (toSource _ _), ← phiBelow_comp_inclusion, Category.assoc,
        Category.assoc, wι])
    (isCocartesianFor_encoded hC hmeet hW he wι (fun x => phiBelow_comp_inclusion (hlabel x))
      h)
    (fun _ => hc) (fun _ => isEquivFor_sourceCell hq hqS hC hb)
    (fun _ => targetCells_sourceCell hq hqS he' wl) hg hf wι
    (fun x => (congrArg (· ≫ f) (cellNat_eq_comp _ (UnitPart.trivialVertex hq) hqS
      (sourcePhi (hlabel x)) (X.isTrivialOn_cone x) (hcone x))).trans (Category.assoc _ _ _))
    (fun x => (congrArg (· ≫ g)
      (((UnitPart.cellNat_eq_cellHom (X.linkObject x) (X.isTrivialOn_linkObject x)
          (UnitPart.mem_trivialCells_of_isTrivialOn (X.isTrivialOn_linkObject x))).trans
        (UnitPart.cellHom_comp _ (UnitPart.mem_trivialCells_of_isTrivialOn he')
          (phiBelow (hlabel x))
          _ (hlink x)).symm).trans
        (congrArg (· ≫ phiBelow (hlabel x))
          (UnitPart.cellNat_eq_cellHom e he'
            (UnitPart.mem_trivialCells_of_isTrivialOn he')).symm))).trans (Category.assoc _ _ _))

end Datum

end CobordismSingularities.Collar

end
