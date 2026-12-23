/-
Comparisons with joinings given on a system of families of discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.JoiningIso
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Pullback
import Canon.Other.Proofs.Lemmas.Category.FullEssSurjDescent

/-!
# Comparisons with joinings from a system of discs

Let a system map to the embedded discs of a surface by equivalences on paths of families, and let
a joining lift to it. A comparison of an action with the lifted joining, on values with operations
which correspond to those of a cocone, gives a comparison with the joining.

## Main definitions

* `DiscSystem.JoinLift`: a joining lifted to a system over the discs.
* `DiscSystem.JoinLift.LiftedIso`: a comparison of an action with the lifted joining.
* `JoinLift.LiftedIso.toJoiningIso`: the comparison with the joining.

## Main results

* `JoinLift.LiftedIso.comparisonAt_toMap`: its value at the families of the system.
-/

universe w v u vE uE uS uY

open CategoryTheory MonoidalCategory Canon DiscConfiguration Topology

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

variable {S : DiscSystem.{uY}} {M : Type uS} [TopologicalSpace M] {o : SurfaceOrientation M}

/-- A joining lifted to a system over the discs: maps of families over the joining which commute
with renumbering, splitting and forgetting as it does. -/
structure JoinLift (φ : Map S (disc o)) (J : DiscJoining o o) where
  /-- The lifted joining. -/
  join : ∀ r, C(S.Y r, S.Y (r + 1))
  toMap_join : ∀ {r : ℕ} (y : S.Y r), φ.toMap (r + 1) (join r y) = J.join r (φ.toMap r y)
  join_relabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (y : S.Y r),
    join r (S.pre (DiscConfiguration.relabel τ) y) =
      S.pre (DiscConfiguration.relabel (fixFirst τ)) (join r y)
  join_pair : ∀ {r : ℕ} (y : S.Y (r + 1)), join (r + 2) (S.pre (pair r) y) =
    S.pre (DiscConfiguration.relabel (rotateThree r)) (S.pre (pair (r + 1))
      (S.pre (DiscConfiguration.relabel (swapFirst r)) (join (r + 1) y)))
  join_drop : ∀ {r : ℕ} (y : S.Y (r + 1)), join r (S.pre (drop r) y) =
    S.pre (drop (r + 1)) (S.pre (DiscConfiguration.relabel (swapFirst r)) (join (r + 1) y))

namespace JoinLift

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {φ : Map S (disc o)} {J : DiscJoining o o} (L : JoinLift φ J)
  {V : Value S A E} (O : Ops V) {r : ℕ}

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
omit [Preadditive E] in
/-- A square carried along isomorphisms of its corners. -/
theorem square_carried {G : E ⥤ E} {x x' y y' : E} {f : x ⟶ y} {f' : x' ⟶ y'} {p : x ≅ x'}
    {q : y ⟶ y'} {u u' v v' : E} {cx : G.obj x ⟶ u} {cx' : G.obj x' ⟶ u'} {cy : G.obj y ⟶ v}
    {cy' : G.obj y' ⟶ v'} {g : u ⟶ v} {g' : u' ⟶ v'} {P : u ⟶ u'} {Q : v ⟶ v'}
    (hf : p.hom ≫ f' = f ≫ q) (hx : G.map p.hom ≫ cx' = cx ≫ P) (hy : G.map q ≫ cy' = cy ≫ Q)
    (hg : P ≫ g' = g ≫ Q) (h : G.map f ≫ cy = cx ≫ g) : G.map f' ≫ cy' = cx' ≫ g' := by
  rw [← cancel_epi (G.map p.hom), ← Functor.map_comp_assoc, hf, Functor.map_comp_assoc, hy,
    reassoc_of% h, reassoc_of% hx, hg]

/-- Renumbering beside the lifted disc. -/
def shiftRelabelAt (a : A) (τ : Equiv.Perm (Fin r)) (y : S.Y r) (X : Fin r → A) :
    V.obj (L.join r (S.pre (DiscConfiguration.relabel τ) y)) (Fin.cons a (X ∘ τ)) ≅
      V.obj (L.join r y) (Fin.cons a X) :=
  V.cast (L.join_relabel τ y) (DiscTuple.cons_fixFirst A a τ X) ≪≫
    O.relabelAt (fixFirst τ) (L.join r y) (Fin.cons a X)

/-- Splitting beside the lifted disc. -/
def shiftFuseAt (a : A) (y : S.Y (r + 1)) (X : Fin (r + 2) → A) :
    V.obj (L.join (r + 2) (S.pre (pair r) y)) (Fin.cons a X) ≅
      V.obj (L.join (r + 1) y) (Fin.cons a ((DiscTuple.merge A r).obj X)) :=
  (V.cast (L.join_pair y) (DiscJoining.cons_split a X) ≪≫ O.relabelAt (rotateThree r) _ _) ≪≫
    O.fuseAt _ _ ≪≫
    (V.cast rfl (DiscJoining.merge_split a X) ≪≫ O.relabelAt (swapFirst r) _ _)

/-- Forgetting beside the lifted disc. -/
def shiftUnitAt (a : A) (y : S.Y (r + 1)) (X : Fin r → A) :
    V.obj (L.join r (S.pre (drop r) y)) (Fin.cons a X) ≅
      V.obj (L.join (r + 1) y) (Fin.cons a (Fin.cons (𝟙_ A) X)) :=
  V.cast (L.join_drop y) rfl ≪≫ O.unitAt _ _ ≪≫
    (V.cast rfl (DiscJoining.cons_addUnit a X) ≪≫ O.relabelAt (swapFirst r) _ _)

/-- A comparison of an action with the lifted joining, natural in the acting object, in the
labels and in paths of families, and compatible with the three operations. -/
structure LiftedIso (F : A ⥤ E ⥤ E) where
  /-- The action at a family puts the lifted disc in front. -/
  comparison : ∀ r, F ⋙ Functor.whiskeringRight (Fin r → A) E E ⋙
      (Functor.whiskeringLeft _ _ _).obj (V r) ≅
    DiscTuple.prepend A r ⋙ Functor.whiskeringLeft _ _ E ⋙
      (Functor.whiskeringLeft _ _ _).obj (FundamentalGroupoid.map (L.join r) ⋙ V (r + 1))
  comparison_relabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (y : S.Y r) (a : A) (X : Fin r → A),
    (F.obj a).mapIso (O.relabelAt τ y X) ≪≫ (((comparison r).app a).app ⟨y⟩).app X =
      (((comparison r).app a).app ⟨S.pre (DiscConfiguration.relabel τ) y⟩).app (X ∘ τ) ≪≫
        L.shiftRelabelAt O a τ y X
  comparison_fuse : ∀ {r : ℕ} (y : S.Y (r + 1)) (a : A) (X : Fin (r + 2) → A),
    (F.obj a).mapIso (O.fuseAt y X) ≪≫
        (((comparison (r + 1)).app a).app ⟨y⟩).app ((DiscTuple.merge A r).obj X) =
      (((comparison (r + 2)).app a).app ⟨S.pre (pair r) y⟩).app X ≪≫ L.shiftFuseAt O a y X
  comparison_unit : ∀ {r : ℕ} (y : S.Y (r + 1)) (a : A) (X : Fin r → A),
    (F.obj a).mapIso (O.unitAt y X) ≪≫
        (((comparison (r + 1)).app a).app ⟨y⟩).app (Fin.cons (𝟙_ A) X) =
      (((comparison r).app a).app ⟨S.pre (drop r) y⟩).app X ≪≫ L.shiftUnitAt O a y X

namespace LiftedIso

variable {L O} {F : A ⥤ E ⥤ E} (c : L.LiftedIso O F) (σ : DiscCocone k A E o)
  (κ : Comparison O (⟨σ.relabel, σ.fuse, σ.unit⟩ : Ops (S := disc o) σ.value) φ (𝟭 E))

/-- The comparison at a family of the system. -/
def liftAt (y : S.Y r) (a : A) (X : Fin r → A) :
    (F.obj a).obj (V.obj y X) ≅ V.obj (L.join r y) (Fin.cons a X) :=
  (((c.comparison r).app a).app ⟨y⟩).app X

omit [Preadditive E] in
/-- Four squares in a row. -/
theorem squares_row {x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : E} {u₁ : x₀ ⟶ x₁} {u₂ : x₁ ⟶ x₂}
    {u₃ : x₂ ⟶ x₃} {u₄ : x₃ ⟶ x₄} {v₁ : y₀ ⟶ y₁} {v₂ : y₁ ⟶ y₂} {v₃ : y₂ ⟶ y₃} {v₄ : y₃ ⟶ y₄}
    {q₀ : x₀ ⟶ y₀} {q₁ : x₁ ⟶ y₁} {q₂ : x₂ ⟶ y₂} {q₃ : x₃ ⟶ y₃} {q₄ : x₄ ⟶ y₄}
    (h₁ : q₀ ≫ v₁ = u₁ ≫ q₁) (h₂ : q₁ ≫ v₂ = u₂ ≫ q₂) (h₃ : q₂ ≫ v₃ = u₃ ≫ q₃)
    (h₄ : q₃ ≫ v₄ = u₄ ≫ q₄) :
    q₀ ≫ v₁ ≫ v₂ ≫ v₃ ≫ v₄ = (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ≫ q₄ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]
  simp only [Category.assoc]

/-- The comparison at a family of the system, between the values of the cocone. -/
def imageAt (y : S.Y r) (a : A) (X : Fin r → A) :
    (F.obj a).obj (σ.value.obj (φ.toMap r y) X) ≅
      σ.value.obj (J.join r (φ.toMap r y)) (Fin.cons a X) :=
  ((F.obj a).mapIso (κ.isoAt y X)).symm ≪≫ c.liftAt y a X ≪≫
    κ.isoAt (L.join r y) (Fin.cons a X) ≪≫ σ.value.cast (L.toMap_join y) rfl

theorem isoAt_natural {y y' : S.Y r} (p : Path y y') (X : Fin r → A) :
    (V.transport p X).hom ≫ (κ.isoAt y' X).hom =
      (κ.isoAt y X).hom ≫ (σ.value.transport (p.map (φ.toMap r).continuous) X).hom :=
  congr_app ((κ.app r).hom.naturality (X := ⟨y⟩) (Y := ⟨y'⟩) (Path.Homotopic.Quotient.mk p)) X

theorem isoAt_map (y : S.Y r) {X X' : Fin r → A} (f : X ⟶ X') :
    ((V r).obj ⟨y⟩).map f ≫ (κ.isoAt y X').hom =
      (κ.isoAt y X).hom ≫ ((σ.value r).obj ⟨φ.toMap r y⟩).map f :=
  ((κ.app r).hom.app ⟨y⟩).naturality f

theorem imageAt_transport {y y' : S.Y r} (p : Path y y') (a : A) (X : Fin r → A) :
    (F.obj a).map (σ.value.transport (p.map (φ.toMap r).continuous) X).hom ≫
        (c.imageAt σ κ y' a X).hom =
      (c.imageAt σ κ y a X).hom ≫ (σ.value.transport
        ((p.map (φ.toMap r).continuous).map (J.join r).continuous) (Fin.cons a X)).hom := by
  have hc : (F.obj a).map (V.transport p X).hom ≫
      ((((c.comparison r).app a).app ⟨y'⟩).app X).hom =
      ((((c.comparison r).app a).app ⟨y⟩).app X).hom ≫
        (V.transport (p.map (L.join r).continuous) (Fin.cons a X)).hom :=
    congr_app (((c.comparison r).hom.app a).naturality (X := ⟨y⟩) (Y := ⟨y'⟩)
      (Path.Homotopic.Quotient.mk p)) X
  have hJ := isoAt_natural σ κ (p.map (L.join r).continuous) (Fin.cons a X)
  have hp : (F.obj a).map (σ.value.transport (p.map (φ.toMap r).continuous) X).hom ≫
      (F.obj a).map (κ.isoAt y' X).inv =
      (F.obj a).map (κ.isoAt y X).inv ≫ (F.obj a).map (V.transport p X).hom := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ ?_
    rw [Iso.comp_inv_eq, Category.assoc, isoAt_natural σ κ p X, Iso.inv_hom_id_assoc]
  have hcast := congrArg Iso.hom (FactorizationHomology.Bridge.JoiningIso.transport_cast_path
    (σ := σ) ((p.map (φ.toMap r).continuous).map (J.join r).continuous)
    ((p.map (L.join r).continuous).map (φ.toMap (r + 1)).continuous)
    (fun t => L.toMap_join (p t)) (L.toMap_join y) (L.toMap_join y') (Fin.cons a X))
  simp only [Iso.trans_hom] at hcast
  exact squares_row hp hc hJ hcast

theorem imageAt_map (y : S.Y r) (a : A) {X X' : Fin r → A} (f : X ⟶ X') :
    (F.obj a).map (((σ.value r).obj ⟨φ.toMap r y⟩).map f) ≫ (c.imageAt σ κ y a X').hom =
      (c.imageAt σ κ y a X).hom ≫ ((σ.value (r + 1)).obj ⟨J.join r (φ.toMap r y)⟩).map
        (((DiscTuple.prepend A r).obj a).map f) := by
  have hc := (((c.comparison r).hom.app a).app ⟨y⟩).naturality f
  have hp : (F.obj a).map (((σ.value r).obj ⟨φ.toMap r y⟩).map f) ≫
      (F.obj a).map (κ.isoAt y X').inv =
      (F.obj a).map (κ.isoAt y X).inv ≫ (F.obj a).map (((V r).obj ⟨y⟩).map f) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ ?_
    rw [Iso.comp_inv_eq, Category.assoc, isoAt_map σ κ, Iso.inv_hom_id_assoc]
  have hJ := isoAt_map σ κ (L.join r y) (((DiscTuple.prepend A r).obj a).map f)
  exact squares_row hp hc hJ (σ.value.cast_natural (L.toMap_join y) _)

theorem imageAt_act (y : S.Y r) {a b : A} (g : a ⟶ b) (X : Fin r → A) :
    (F.map g).app _ ≫ (c.imageAt σ κ y b X).hom =
      (c.imageAt σ κ y a X).hom ≫ ((σ.value (r + 1)).obj ⟨J.join r (φ.toMap r y)⟩).map
        (((DiscTuple.prepend A r).map g).app X) := by
  have hc := congr_app (congr_app ((c.comparison r).hom.naturality g) ⟨y⟩) X
  have hJ := isoAt_map σ κ (L.join r y) (((DiscTuple.prepend A r).map g).app X)
  exact squares_row ((F.map g).naturality (κ.isoAt y X).inv).symm hc hJ
    (σ.value.cast_natural (L.toMap_join y) _)

/-- The comparison for one acting object, on the families of the system. -/
def imageIso (a : A) (r : ℕ) :
    FundamentalGroupoid.map (φ.toMap r) ⋙
        (σ.value r ⋙ (Functor.whiskeringRight _ _ _).obj (F.obj a)) ≅
      FundamentalGroupoid.map (φ.toMap r) ⋙ ((FundamentalGroupoid.map (J.join r) ⋙
        σ.value (r + 1)) ⋙ (Functor.whiskeringLeft _ _ E).obj ((DiscTuple.prepend A r).obj a)) :=
  NatIso.ofComponents (fun y => NatIso.ofComponents (fun X => c.imageAt σ κ y.as a X)
      fun f => c.imageAt_map σ κ y.as a f) <| by
    rintro y y' ⟨p⟩
    ext X
    exact c.imageAt_transport σ κ p a X

variable [∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence]

/-- The comparison of the action with the joining on the values of the cocone. -/
def descendedComparison (r : ℕ) :
    F ⋙ Functor.whiskeringRight (Fin r → A) E E ⋙
        (Functor.whiskeringLeft _ _ _).obj (σ.value r) ≅
      DiscTuple.prepend A r ⋙ Functor.whiskeringLeft _ _ E ⋙
        (Functor.whiskeringLeft _ _ _).obj (FundamentalGroupoid.map (J.join r) ⋙ σ.value (r + 1)) :=
  NatIso.ofComponents
    (fun a => (FundamentalGroupoid.map (φ.toMap r)).descendNatIso (c.imageIso σ κ a r)) <| by
    intro a b g
    refine (FundamentalGroupoid.map (φ.toMap r)).natTrans_ext_of_essSurj fun y => ?_
    ext X
    simp only [NatTrans.comp_app, Functor.descendNatIso]
    rw [Functor.descendTrans_app_obj, Functor.descendTrans_app_obj]
    exact c.imageAt_act σ κ y.as g X

theorem descendedComparison_app (y : S.Y r) (a : A) (X : Fin r → A) :
    (((c.descendedComparison σ κ r).app a).app ⟨φ.toMap r y⟩).app X = c.imageAt σ κ y a X :=
  Iso.ext (congr_app ((FundamentalGroupoid.map (φ.toMap r)).descendTrans_app_obj
    (c.imageIso σ κ a r).hom ⟨y⟩) X)

theorem descendedComparison_natural {e e' : DiscEmbeddings o r} (p : Path e e') (a : A)
    (X : Fin r → A) :
    (F.obj a).map (σ.value.transport p X).hom ≫
        ((((c.descendedComparison σ κ r).app a).app ⟨e'⟩).app X).hom =
      ((((c.descendedComparison σ κ r).app a).app ⟨e⟩).app X).hom ≫
        (σ.value.transport (p.map (J.join r).continuous) (Fin.cons a X)).hom :=
  congr_app (((c.descendedComparison σ κ r).hom.app a).naturality (X := ⟨e⟩) (Y := ⟨e'⟩)
    (Path.Homotopic.Quotient.mk p)) X

omit [Preadditive E] in
/-- Three squares in a row, the last of two identifications. -/
theorem image_square {x₀ x₁ x₂ x₃ x₄ y₀ y₁ y₂ y₃ y₄ : E} {u₁ : x₀ ⟶ x₁} {u₂ : x₁ ⟶ x₂}
    {u₃ : x₂ ⟶ x₃} {u₄ : x₃ ⟶ x₄} {v₁ : y₀ ⟶ y₁} {v₂ : y₁ ⟶ y₂} {v₃ : y₂ ⟶ y₃} {v₄ : y₃ ⟶ y₄}
    {q₀ : x₀ ⟶ y₀} {q₁ : x₁ ⟶ y₁} {q₂ : x₂ ⟶ y₂} {q₄ : x₄ ⟶ y₄}
    (h₁ : q₀ ≫ v₁ = u₁ ≫ q₁) (h₂ : q₁ ≫ v₂ = u₂ ≫ q₂)
    (h₃ : q₂ ≫ v₃ ≫ v₄ = u₃ ≫ u₄ ≫ q₄) :
    q₀ ≫ v₁ ≫ v₂ ≫ v₃ ≫ v₄ = (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ≫ q₄ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

/-- An equation of operations of the system gives the one of those of the cocone. -/
theorem square_image (a : A) {p q : ℕ} {x : S.Y p} {y : S.Y q} {x' : DiscEmbeddings o p}
    {y' : DiscEmbeddings o q} {X : Fin p → A} {Y : Fin q → A} {f : V.obj x X ≅ V.obj y Y}
    {f' : σ.value.obj x' X ≅ σ.value.obj y' Y}
    {g : V.obj (L.join p x) (Fin.cons a X) ≅ V.obj (L.join q y) (Fin.cons a Y)}
    {g' : σ.value.obj (J.join p x') (Fin.cons a X) ≅ σ.value.obj (J.join q y') (Fin.cons a Y)}
    (hf : κ.Related f f') (hg : κ.Related g g')
    (h : (F.obj a).mapIso f ≪≫ (((c.comparison q).app a).app ⟨y⟩).app Y =
      (((c.comparison p).app a).app ⟨x⟩).app X ≪≫ g) :
    (F.obj a).map f'.hom ≫ ((((c.descendedComparison σ κ q).app a).app ⟨y'⟩).app Y).hom =
      ((((c.descendedComparison σ κ p).app a).app ⟨x'⟩).app X).hom ≫ g'.hom := by
  obtain ⟨rfl, rfl, ef⟩ := hf
  obtain ⟨hx, hy, eg⟩ := hg
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, Functor.mapIso_hom] at h'
  have ef' : f.hom ≫ (κ.isoAt y Y).hom = (κ.isoAt x X).hom ≫ f'.hom :=
    (congrArg (_ ≫ ·) (Category.comp_id _).symm).trans
      (ef.trans (congrArg (_ ≫ ·) (Category.id_comp _)))
  have eg' : g.hom ≫ (κ.isoAt (L.join q y) (Fin.cons a Y)).hom ≫ (σ.value.cast hy rfl).hom =
      (κ.isoAt (L.join p x) (Fin.cons a X)).hom ≫ (σ.value.cast hx rfl).hom ≫ g'.hom := eg
  have hp : (F.obj a).map f'.hom ≫ (F.obj a).map (κ.isoAt y Y).inv =
      (F.obj a).map (κ.isoAt x X).inv ≫ (F.obj a).map f.hom := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ ?_
    rw [Iso.comp_inv_eq, Category.assoc, ef', Iso.inv_hom_id_assoc]
  rw [c.descendedComparison_app σ κ, c.descendedComparison_app σ κ]
  exact image_square hp h' eg' 

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
omit [MonoidalCategory A] in
/-- Every family is joined to the image of a family of the system. -/
theorem exists_path_toMap (e : DiscEmbeddings o r) :
    ∃ y, Nonempty (Path (φ.toMap r y) e) :=
  let G := FundamentalGroupoid.map (φ.toMap r)
  let ⟨p, _⟩ := Path.Homotopic.Quotient.mk_surjective (G.objObjPreimageIso ⟨e⟩).hom
  ⟨(G.objPreimage ⟨e⟩).as, ⟨p⟩⟩

/-- A comparison with the lifted joining gives one with the joining. -/
def toJoiningIso : JoiningIso J σ F where
  comparison := c.descendedComparison σ κ
  comparison_relabel {r} τ e a X := by
    obtain ⟨y, ⟨p⟩⟩ := exists_path_toMap (φ := φ) e
    refine Iso.ext (square_carried
      (p := σ.value.transport (p.map (DiscConfiguration.relabel τ).precomp.continuous) (X ∘ τ))
      (σ.relabelAt_natural τ p X) (c.descendedComparison_natural σ κ _ a _)
      (c.descendedComparison_natural σ κ p a X) ?_
      (c.square_image σ κ a (g' := J.shiftRelabelAt σ a τ (φ.toMap r y) X)
        (κ.related_relabelAt τ y X rfl) ?_ (c.comparison_relabel τ y a X)))
    · exact congrArg Iso.hom (σ.transport_move (fixFirst τ) (p.map (J.join r).continuous)
        ((p.map (DiscConfiguration.relabel τ).precomp.continuous).map (J.join r).continuous)
        (fun t => J.join_relabel τ (p t)) (J.join_relabel τ _) (J.join_relabel τ e)
        (DiscTuple.cons_fixFirst A a τ X))
    · exact (κ.related_cast _ _ (J.join_relabel τ _)
        ((L.toMap_join _).trans (congrArg (J.join _) (φ.toMap_pre _ y)))).trans
        (κ.related_relabelAt _ _ _ (L.toMap_join y))
  comparison_fuse {r} e a X := by
    obtain ⟨y, ⟨p⟩⟩ := exists_path_toMap (φ := φ) e
    refine Iso.ext (square_carried
      (p := σ.value.transport (p.map (pair r).precomp.continuous) X)
      (σ.fuseAt_transport p X).symm (c.descendedComparison_natural σ κ _ a _)
      (c.descendedComparison_natural σ κ p a _) ?_
      (c.square_image σ κ a (g' := J.shiftFuseAt σ a (φ.toMap (r + 1) y) X)
        (κ.related_fuseAt y X rfl) ?_ (c.comparison_fuse y a X)))
    · exact congrArg Iso.hom (J.transport_shiftFuseAt σ a (p.map (J.join (r + 1)).continuous)
        ((p.map (pair r).precomp.continuous).map (J.join (r + 2)).continuous)
        (fun t => J.join_pair (p t)) X)
    · exact ((κ.related_cast _ _ (J.join_pair _)
          ((L.toMap_join _).trans (congrArg (J.join _) (φ.toMap_pre _ y)))).trans
        (κ.related_relabelAt _ _ _ ((φ.toMap_pre _ _).trans
          (congrArg _ ((φ.toMap_pre _ _).trans (congrArg _ (L.toMap_join y))))))).trans
          ((κ.related_fuseAt _ _ ((φ.toMap_pre _ _).trans (congrArg _ (L.toMap_join y)))).trans
            ((κ.related_cast _ _ rfl ((φ.toMap_pre _ _).trans (congrArg _ (L.toMap_join y)))).trans
              (κ.related_relabelAt _ _ _ (L.toMap_join y))))
  comparison_unit {r} e a X := by
    obtain ⟨y, ⟨p⟩⟩ := exists_path_toMap (φ := φ) e
    refine Iso.ext (square_carried
      (p := σ.value.transport (p.map (drop r).precomp.continuous) X)
      (congrArg Iso.hom (σ.transport_unit p _ (fun _ => rfl) X))
      (c.descendedComparison_natural σ κ _ a _)
      (c.descendedComparison_natural σ κ p a _) ?_
      (c.square_image σ κ a (g' := J.shiftUnitAt σ a (φ.toMap (r + 1) y) X)
        (κ.related_unitAt y X rfl) ?_ (c.comparison_unit y a X)))
    · exact congrArg Iso.hom (J.transport_shiftUnitAt σ a (p.map (J.join (r + 1)).continuous)
        ((p.map (drop r).precomp.continuous).map (J.join r).continuous)
        (fun t => J.join_drop (p t)) X)
    · exact (κ.related_cast _ _ (J.join_drop _)
        ((L.toMap_join _).trans (congrArg (J.join _) (φ.toMap_pre _ y)))).trans
        ((κ.related_unitAt _ _ ((φ.toMap_pre _ _).trans (congrArg _ (L.toMap_join y)))).trans
          ((κ.related_cast _ _ rfl ((φ.toMap_pre _ _).trans (congrArg _ (L.toMap_join y)))).trans
            (κ.related_relabelAt _ _ _ (L.toMap_join y))))

theorem comparisonAt_toMap (y : S.Y r) (a : A) (X : Fin r → A) :
    (c.toJoiningIso σ κ).comparisonAt (φ.toMap r y) a X = c.imageAt σ κ y a X :=
  c.descendedComparison_app σ κ y a X

end LiftedIso

end JoinLift

end FactorizationHomology.Bridge.DiscSystem
