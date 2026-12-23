/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/FundamentalGroupoid/InducedMaps.lean
  Copyright (c) 2022 Praneeth Kolichala. Authors: Praneeth Kolichala, Yury Kudryashov
-/
/-
Comparisons of an action with joining, and their behaviour along a continuous family of joinings.
-/
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Operations
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.Naturality
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Comparisons with joinings

An action on the values of a cocone may be compared with putting the disc of any joining in front
of the families carried along its map.  At the joining of a marked interval this is a comparison at
the marked interval; along a continuous family of joinings comparisons move, with the same action
of the unit and, for matching isotopies of pairs, the same associativity at the distinguished
object.

* `FactorizationHomology.Bridge.JoiningIso`: the comparisons.
* `JoiningIso.toJoinCoconeIso`: at the joining of a marked interval.
* `JoiningIso.moved`, `moved_unitIso`, `moved_tensorIso`: along a family of joinings.
-/

universe w v u vE uE uS

open CategoryTheory MonoidalCategory Topology

noncomputable section

namespace FactorizationHomology.Bridge

open Canon (BalancedBraided DiscValue DiscEmbeddings DiscConfiguration SurfaceOrientation
  MarkedInterval DiscJoining)

/-- The two halves of the boundary of a square are homotopic after mapping the square. -/
theorem homotopic_square {X : Type*} [TopologicalSpace X]
    (H : C(unitInterval × unitInterval, X)) {a b c d : X}
    (p : Path a b) (q : Path b d) (p' : Path a c) (q' : Path c d) (hp : ∀ s, p s = H (0, s))
    (hq : ∀ t, q t = H (t, 1)) (hp' : ∀ t, p' t = H (t, 0)) (hq' : ∀ s, q' s = H (1, s)) :
    (p.trans q).Homotopic (p'.trans q') := by
  let p₁ : Path ((0, 0) : unitInterval × unitInterval) (1, 1) :=
    .prod (.trans (.refl _) .id) (.trans .id (.refl _))
  let p₂ : Path ((0, 0) : unitInterval × unitInterval) (1, 1) :=
    .prod (.trans .id (.refl _)) (.trans (.refl _) .id)
  have h : p₁.Homotopic p₂ := ⟨Path.Homotopic.prodHomotopy
    (.trans (.reflTrans _) (.symm <| .transRefl _))
    (.trans (.transRefl _) (.symm <| .reflTrans _))⟩
  obtain rfl : a = H (0, 0) := p.source.symm.trans (hp 0)
  obtain rfl : d = H (1, 1) := q.target.symm.trans (hq 1)
  have e₁ : p.trans q = p₁.map H.continuous := Path.ext (funext fun t => by
    simp only [p₁, Path.map_coe, Function.comp_apply, Path.prod_coe, Path.trans_apply]
    split_ifs <;> simp [hp, hq])
  have e₂ : p'.trans q' = p₂.map H.continuous := Path.ext (funext fun t => by
    simp only [p₂, Path.map_coe, Function.comp_apply, Path.prod_coe, Path.trans_apply]
    split_ifs <;> simp [hp', hq'])
  rw [e₁, e₂]
  exact h.map H

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}

/-- An isomorphism of cocones, natural in the acting object, from a cocone followed by the action
to the cocone with the disc of a joining, labelled by that object, in front. -/
structure JoiningIso (J : DiscJoining o o) (σ : Canon.DiscCocone k A E o) (F : A ⥤ E ⥤ E) where
  /-- The action at a family of discs puts the disc of the joining in front. -/
  comparison : ∀ r,
    F ⋙ Functor.whiskeringRight (Fin r → A) E E ⋙
        (Functor.whiskeringLeft _ _ _).obj (σ.value r) ≅
      Canon.DiscTuple.prepend A r ⋙ Functor.whiskeringLeft _ _ E ⋙
        (Functor.whiskeringLeft _ _ _).obj (FundamentalGroupoid.map (J.join r) ⋙ σ.value (r + 1))
  comparison_relabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r) (a : A)
    (X : Fin r → A),
    (F.obj a).mapIso (DiscValue.relabelAt (σ.relabel τ) e X) ≪≫
        (((comparison r).app a).app ⟨e⟩).app X =
      (((comparison r).app a).app ⟨(DiscConfiguration.relabel τ).precomp e⟩).app (X ∘ τ) ≪≫
        DiscJoining.shiftRelabelAt J σ a τ e X
  comparison_fuse : ∀ {r : ℕ} (e : DiscEmbeddings o (r + 1)) (a : A) (X : Fin (r + 2) → A),
    (F.obj a).mapIso (DiscValue.fuseAt σ.fuse e X) ≪≫
        (((comparison (r + 1)).app a).app ⟨e⟩).app ((Canon.DiscTuple.merge A r).obj X) =
      (((comparison (r + 2)).app a).app ⟨(DiscConfiguration.pair r).precomp e⟩).app X ≪≫
        DiscJoining.shiftFuseAt J σ a e X
  comparison_unit : ∀ {r : ℕ} (e : DiscEmbeddings o (r + 1)) (a : A) (X : Fin r → A),
    (F.obj a).mapIso (DiscValue.unitAt σ.unit e X) ≪≫
        (((comparison (r + 1)).app a).app ⟨e⟩).app (Fin.cons (𝟙_ A) X) =
      (((comparison r).app a).app ⟨(DiscConfiguration.drop r).precomp e⟩).app X ≪≫
        DiscJoining.shiftUnitAt J σ a e X

/-- A joining carries no discs to its disc. -/
theorem join_zero_discs (J : DiscJoining o o) (e : DiscEmbeddings o 0) : J.join 0 e = J.disc :=
  DiscEmbeddings.ext (Fin.cases (J.join_zero e) fun i => i.elim0)

namespace JoiningIso

variable {J K : DiscJoining o o} {σ : Canon.DiscCocone k A E o} {F : A ⥤ E ⥤ E}
  (T : JoiningIso J σ F) {r : ℕ}

/-- The comparison at one family of discs. -/
def comparisonAt (e : DiscEmbeddings o r) (a : A) (X : Fin r → A) :
    (F.obj a).obj (σ.value.obj e X) ≅ σ.value.obj (J.join r e) (Fin.cons a X) :=
  (((T.comparison r).app a).app ⟨e⟩).app X

/-- An object acting on the distinguished object is the disc of the joining labelled by it. -/
def markedValue (a : A) :
    (F.obj a).obj σ.distinguished ≅ σ.value.obj J.disc (Fin.cons a Fin.elim0) :=
  T.comparisonAt _ a _ ≪≫ σ.value.cast (join_zero_discs J _) rfl

/-- The action of the unit on the distinguished object. -/
def unitIso : (F.obj (𝟙_ A)).obj σ.distinguished ≅ σ.distinguished :=
  T.markedValue (𝟙_ A) ≪≫ (DiscValue.unitAt σ.unit J.disc Fin.elim0).symm ≪≫
    σ.value.cast (DiscEmbeddings.ext fun i => i.elim0) rfl

/-- Acting twice on the distinguished object, for an isotopy of the two halves of the disc to the
disc and its image. -/
def tensorIso (γ : Path ((DiscConfiguration.pair 0).precomp J.disc)
      ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp (J.join 1 J.disc))) (a b : A) :
    (F.obj b).obj ((F.obj a).obj σ.distinguished) ≅ (F.obj (a ⊗ b)).obj σ.distinguished :=
  (F.obj b).mapIso (T.markedValue a) ≪≫
    T.comparisonAt J.disc b _ ≪≫
    (DiscValue.relabelAt (σ.relabel (Canon.swapFirst 0)) _
      (Fin.cons b (Fin.cons a Fin.elim0))).symm ≪≫
    σ.value.cast rfl (Canon.DiscTuple.cons_swapFirst a b Fin.elim0).symm ≪≫
    (σ.value.transport γ _).symm ≪≫
    DiscValue.fuseAt σ.fuse J.disc (Fin.cons a (Fin.cons b Fin.elim0)) ≪≫
    (T.markedValue (a ⊗ b)).symm

theorem comparisonAt_transport {e e' : DiscEmbeddings o r} (p : Path e e') (a : A)
    (X : Fin r → A) :
    (F.obj a).map (σ.value.transport p X).hom ≫ (T.comparisonAt e' a X).hom =
      (T.comparisonAt e a X).hom ≫
        (σ.value.transport (p.map (J.join r).continuous) (Fin.cons a X)).hom :=
  congrArg (fun t => t.app X) (((T.comparison r).hom.app a).naturality (X := ⟨e⟩) (Y := ⟨e'⟩)
    (Path.Homotopic.Quotient.mk p))

/-- A comparison with the joining of a marked interval is a comparison at the marked interval. -/
def toJoinCoconeIso {I : MarkedInterval o} (T : JoiningIso I.toJoining σ F) :
    MarkedInterval.JoinCoconeIso I σ F where
  comparison := T.comparison
  comparison_relabel τ e a X := T.comparison_relabel τ e a X
  comparison_fuse e a b c U :=
    (T.comparison_fuse e a (Fin.cons b (Fin.cons c U))).trans
      (congrArg (_ ≪≫ ·) (Iso.trans_assoc _ _ _))
  comparison_unit e a X := T.comparison_unit e a X

section Moved

variable (L : unitInterval → DiscJoining o o)
  (hL : ∀ r, Continuous fun q : unitInterval × DiscEmbeddings o r => (L q.1).join r q.2)

/-- The joinings of the first and the last time are homotopic. -/
def joinHomotopy (r : ℕ) : ((L 0).join r).Homotopy ((L 1).join r) where
  toFun q := (L q.1).join r q.2
  continuous_toFun := hL r
  map_zero_left _ := rfl
  map_one_left _ := rfl

include hL in
theorem continuous_disc : Continuous fun t => (L t).disc :=
  ((hL 0).comp (continuous_id.prodMk continuous_const)).congr fun t =>
    join_zero_discs (L t) (DiscEmbeddings.empty o)

/-- The disc as a path. -/
def discPath : Path (L 0).disc (L 1).disc where
  toFun t := (L t).disc
  continuous_toFun := continuous_disc L hL
  source' := rfl
  target' := rfl

/-- The disc with its image, at each time, as a path. -/
def pushedPath : Path ((L 0).join 1 (L 0).disc) ((L 1).join 1 (L 1).disc) where
  toFun t := (L t).join 1 (L t).disc
  continuous_toFun := (hL 1).comp (continuous_id.prodMk (continuous_disc L hL))
  source' := rfl
  target' := rfl

theorem homotopic_pushedPath :
    (((discPath L hL).map ((L 0).join 1).continuous).trans
      ((joinHomotopy L hL 1).evalAt (L 1).disc)).Homotopic (pushedPath L hL) := by
  let H : C(unitInterval × unitInterval, DiscEmbeddings o 2) :=
    ⟨fun q => (L q.1).join 1 (L q.2).disc,
      (hL 1).comp (continuous_fst.prodMk ((continuous_disc L hL).comp continuous_snd))⟩
  let p₁ : Path ((0, 0) : unitInterval × unitInterval) (1, 1) :=
    .prod (.trans (.refl _) .id) (.trans .id (.refl _))
  have h : p₁.Homotopic (.prod .id .id) := ⟨Path.Homotopic.prodHomotopy
    (.reflTrans _) (.transRefl _)⟩
  have e₁ : ((discPath L hL).map ((L 0).join 1).continuous).trans
      ((joinHomotopy L hL 1).evalAt (L 1).disc) = p₁.map H.continuous :=
    Path.ext (funext fun t => by
      simp only [p₁, Path.map_coe, Function.comp_apply, Path.prod_coe, Path.trans_apply]
      split_ifs <;> rfl)
  have e₂ : pushedPath L hL = (Path.prod Path.id Path.id).map H.continuous :=
    Path.ext (funext fun t => rfl)
  rw [e₁, e₂]
  exact h.map H

omit [Preadditive E] in
/-- A square continued by a square. -/
theorem square_trans {P P' Q Q' R R' : E} {f : P ≅ P'} {c : P' ≅ Q'} {c' : P ≅ Q} {M : Q ≅ Q'}
    {q : Q' ≅ R'} {q' : Q ≅ R} {M' : R ≅ R'} {d : P' ≅ R'} {d' : P ≅ R} (hd : d = c ≪≫ q)
    (hd' : d' = c' ≪≫ q') (h : f ≪≫ c = c' ≪≫ M) (h' : q' ≪≫ M' = M ≪≫ q) :
    f ≪≫ d = d' ≪≫ M' := by
  rw [hd, hd', ← Iso.trans_assoc, h, Iso.trans_assoc, ← h', Iso.trans_assoc]

omit [Preadditive E] in
/-- Three squares in a row. -/
theorem squares_trans {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : E} {m₁ : X₀ ≅ X₁} {f : X₁ ≅ X₂} {m₂ : X₂ ≅ X₃}
    {m₁' : Y₀ ≅ Y₁} {f' : Y₁ ≅ Y₂} {m₂' : Y₂ ≅ Y₃} {q₀ : X₀ ≅ Y₀} {q₁ : X₁ ≅ Y₁} {q₂ : X₂ ≅ Y₂}
    {q₃ : X₃ ≅ Y₃} (h₁ : q₀ ≪≫ m₁' = m₁ ≪≫ q₁) (h₂ : q₁ ≪≫ f' = f ≪≫ q₂)
    (h₃ : q₂ ≪≫ m₂' = m₂ ≪≫ q₃) :
    q₀ ≪≫ m₁' ≪≫ f' ≪≫ m₂' = (m₁ ≪≫ f ≪≫ m₂) ≪≫ q₃ := by
  simp only [Iso.trans_assoc]
  rw [← Iso.trans_assoc q₀, h₁, Iso.trans_assoc, ← Iso.trans_assoc q₁, h₂, Iso.trans_assoc, h₃]

/-- Transports along equal paths commute with identifications. -/
theorem transport_cast_path {x y x' y' : DiscEmbeddings o r} (p : Path x y) (q : Path x' y')
    (hpq : ∀ t, q t = p t) (hx : x' = x) (hy : y' = y) (X : Fin r → A) :
    σ.value.transport q X ≪≫ σ.value.cast hy (rfl : X = X) =
      σ.value.cast hx (rfl : X = X) ≪≫ σ.value.transport p X := by
  subst hx hy
  obtain rfl : q = p := Path.ext (funext hpq)
  simp [DiscValue.cast]

/-- The comparison at the last time: that at the first, then the movement of the joinings. -/
def movedComparison (T : JoiningIso (L 0) σ F) (r : ℕ) :
    F ⋙ Functor.whiskeringRight (Fin r → A) E E ⋙
        (Functor.whiskeringLeft _ _ _).obj (σ.value r) ≅
      Canon.DiscTuple.prepend A r ⋙ Functor.whiskeringLeft _ _ E ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (FundamentalGroupoid.map ((L 1).join r) ⋙ σ.value (r + 1)) :=
  T.comparison r ≪≫ Functor.isoWhiskerLeft (Canon.DiscTuple.prepend A r)
    (Functor.isoWhiskerLeft (Functor.whiskeringLeft _ _ E)
      ((Functor.whiskeringLeft _ _ _).mapIso (Functor.isoWhiskerRight
        (asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso (joinHomotopy L hL r)))
        (σ.value (r + 1)))))

variable (T : JoiningIso (L 0) σ F)

theorem movedComparison_app (e : DiscEmbeddings o r) (a : A) (X : Fin r → A) :
    (((movedComparison L hL T r).app a).app ⟨e⟩).app X = T.comparisonAt e a X ≪≫
      σ.value.transport ((joinHomotopy L hL r).evalAt e) (Fin.cons a X) :=
  Iso.ext rfl

/-- The comparison moved along the family. -/
def moved : JoiningIso (L 1) σ F where
  comparison := movedComparison L hL T
  comparison_relabel {r} τ e a X :=
    square_trans (movedComparison_app L hL T e a X)
      (movedComparison_app L hL T ((DiscConfiguration.relabel τ).precomp e) a (X ∘ τ))
      (T.comparison_relabel τ e a X)
      (σ.transport_move (Canon.fixFirst τ) ((joinHomotopy L hL r).evalAt e)
        ((joinHomotopy L hL r).evalAt ((DiscConfiguration.relabel τ).precomp e))
        (fun t => (L t).join_relabel τ e) ((L 0).join_relabel τ e)
        ((L 1).join_relabel τ e) (Canon.DiscTuple.cons_fixFirst A a τ X))
  comparison_fuse {r} e a X :=
    square_trans (movedComparison_app L hL T e a _)
      (movedComparison_app L hL T ((DiscConfiguration.pair r).precomp e) a X)
      (T.comparison_fuse e a X) (by
        let p₁ := ((joinHomotopy L hL (r + 1)).evalAt e).map
          (DiscConfiguration.relabel (Canon.swapFirst r)).precomp.continuous
        let p₂ := p₁.map (DiscConfiguration.pair (r + 1)).precomp.continuous
        exact squares_trans
          (σ.transport_move (Canon.rotateThree r) p₂
            ((joinHomotopy L hL (r + 2)).evalAt ((DiscConfiguration.pair r).precomp e))
            (fun t => (L t).join_pair e) ((L 0).join_pair e) ((L 1).join_pair e)
            (DiscJoining.cons_split a X))
          (σ.transport_fuse p₁ p₂ (fun _ => rfl) _)
          (σ.transport_move (Canon.swapFirst r) ((joinHomotopy L hL (r + 1)).evalAt e) p₁
            (fun _ => rfl) rfl rfl (DiscJoining.merge_split a X)))
  comparison_unit {r} e a X :=
    square_trans (movedComparison_app L hL T e a _)
      (movedComparison_app L hL T ((DiscConfiguration.drop r).precomp e) a X)
      (T.comparison_unit e a X) (by
        let p₁ := ((joinHomotopy L hL (r + 1)).evalAt e).map
          (DiscConfiguration.relabel (Canon.swapFirst r)).precomp.continuous
        let p₂ := p₁.map (DiscConfiguration.drop (r + 1)).precomp.continuous
        exact squares_trans
          (transport_cast_path p₂
            ((joinHomotopy L hL r).evalAt ((DiscConfiguration.drop r).precomp e))
            (fun t => (L t).join_drop e) ((L 0).join_drop e) ((L 1).join_drop e) (Fin.cons a X))
          (σ.transport_unit p₁ p₂ (fun _ => rfl) _)
          (σ.transport_move (Canon.swapFirst r) ((joinHomotopy L hL (r + 1)).evalAt e) p₁
            (fun _ => rfl) rfl rfl (DiscJoining.cons_addUnit a X)))

omit [Preadditive E] in
/-- A comparison continued by a transport, followed by an identification. -/
theorem marked_moved {X Y Y' Z Z' : E} {d : X ≅ Y'} {c : X ≅ Y} {q : Y ≅ Y'} {c₁ : Y' ≅ Z'}
    {c₀ : Y ≅ Z} {p : Z ≅ Z'} (hd : d = c ≪≫ q) (h : q ≪≫ c₁ = c₀ ≪≫ p) :
    (d ≪≫ c₁).hom = (c ≪≫ c₀).hom ≫ p.hom := by
  rw [hd, Iso.trans_assoc, h]
  simp

omit [Preadditive E] in
/-- The associativity at the distinguished object, after moving. -/
theorem tensor_moved {G : E ⥤ E} {W D₀ D₁ G₀ G₁ R₀ R₁ S₀ S₁ M₀ M₁ N₀ N₁ Z : E}
    {m₀ : W ⟶ D₀} {m₁ : W ⟶ D₁} {p : D₀ ⟶ D₁} {c₀ : G.obj D₀ ⟶ G₀} {c₁ : G.obj D₁ ⟶ G₁}
    {t : G₀ ⟶ G₁} {r₀ : G₀ ⟶ R₀} {r₁ : G₁ ⟶ R₁} {u : R₀ ⟶ R₁} {i₀ : R₀ ⟶ S₀} {i₁ : R₁ ⟶ S₁}
    {u' : S₀ ⟶ S₁} {a₀ : S₀ ⟶ M₀} {a₁ : S₁ ⟶ M₁} {f₀ : M₀ ⟶ N₀} {f₁ : M₁ ⟶ N₁} {n₀ : Z ≅ N₀}
    {n₁ : Z ≅ N₁} {P : N₀ ≅ N₁} (h₁ : G.map p ≫ c₁ = c₀ ≫ t) (h₂ : t ≫ r₁ = r₀ ≫ u)
    (h₃ : u' ≫ a₁ ≫ f₁ ≫ P.inv = a₀ ≫ f₀) (hm : m₁ = m₀ ≫ p) (hn : n₁.hom = n₀.hom ≫ P.hom)
    (hi : i₀ ≫ u' = u ≫ i₁) :
    G.map m₁ ≫ c₁ ≫ r₁ ≫ i₁ ≫ a₁ ≫ f₁ ≫ n₁.inv =
      G.map m₀ ≫ c₀ ≫ r₀ ≫ i₀ ≫ a₀ ≫ f₀ ≫ n₀.inv := by
  have hn' : n₁.inv = P.inv ≫ n₀.inv := by
    rw [← cancel_epi n₁.hom, n₁.hom_inv_id, hn]
    simp
  rw [hm, hn', Functor.map_comp, Category.assoc, reassoc_of% h₁, reassoc_of% h₂,
    ← reassoc_of% hi, reassoc_of% h₃]

theorem markedValue_moved (a : A) :
    ((moved L hL T).markedValue a).hom =
      (T.markedValue a).hom ≫ (σ.value.transport (discPath L hL) (Fin.cons a Fin.elim0)).hom := by
  have h := transport_cast_path (σ := σ) (discPath L hL)
    ((joinHomotopy L hL 0).evalAt (DiscEmbeddings.empty o))
    (fun t => join_zero_discs (L t) _) (join_zero_discs (L 0) _) (join_zero_discs (L 1) _)
    (Fin.cons a Fin.elim0)
  exact marked_moved (movedComparison_app L hL T (DiscEmbeddings.empty o) a Fin.elim0) h

/-- The unit acts at the distinguished object as before. -/
theorem moved_unitIso : (moved L hL T).unitIso = T.unitIso := by
  refine Iso.ext ?_
  let q : Path ((DiscConfiguration.drop 0).precomp (L 0).disc)
      ((DiscConfiguration.drop 0).precomp (L 1).disc) :=
    (discPath L hL).map (DiscConfiguration.drop 0).precomp.continuous
  have h₂ := congrArg Iso.hom (σ.transport_unit (discPath L hL) q (fun _ => rfl) Fin.elim0)
  have h₃ := congrArg Iso.hom (transport_cast_path (σ := σ) (Path.refl (DiscEmbeddings.empty o)) q
    (fun t => DiscEmbeddings.ext fun i => i.elim0) (DiscEmbeddings.ext fun i => i.elim0)
    (DiscEmbeddings.ext fun i => i.elim0) Fin.elim0)
  simp only [Iso.trans_hom] at h₂ h₃
  rw [DiscValue.transport_refl] at h₃
  show ((moved L hL T).markedValue (𝟙_ A)).hom ≫
      (DiscValue.unitAt σ.unit (L 1).disc Fin.elim0).inv ≫ _ = _
  rw [markedValue_moved]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  rw [← Category.assoc]
  refine (congrArg (· ≫ _) ?_).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (h₃.trans (Category.comp_id _))))
  rw [Iso.comp_inv_eq, Category.assoc, h₂]
  exact (Iso.inv_hom_id_assoc _ _).symm

/-- Acting twice on the distinguished object is as before, for isotopies which the family carries
one to the other. -/
theorem moved_tensorIso (γ₀ : Path ((DiscConfiguration.pair 0).precomp (L 0).disc)
      ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp ((L 0).join 1 (L 0).disc)))
    (γ₁ : Path ((DiscConfiguration.pair 0).precomp (L 1).disc)
      ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp ((L 1).join 1 (L 1).disc)))
    (hm : (((discPath L hL).map (DiscConfiguration.pair 0).precomp.continuous).trans γ₁).Homotopic
      (γ₀.trans ((pushedPath L hL).map
        (DiscConfiguration.relabel (Canon.swapFirst 0)).precomp.continuous))) (a b : A) :
    (moved L hL T).tensorIso γ₁ a b = T.tensorIso γ₀ a b := by
  refine Iso.ext ?_
  let P := discPath L hL
  let Q' := (pushedPath L hL).map
    (DiscConfiguration.relabel (Canon.swapFirst 0)).precomp.continuous
  have h₁ : (F.obj b).map (σ.value.transport P (Fin.cons a Fin.elim0)).hom ≫
      (T.comparisonAt (L 1).disc b (Fin.cons a Fin.elim0)).hom ≫
        (σ.value.transport ((joinHomotopy L hL 1).evalAt (L 1).disc) _).hom =
      (T.comparisonAt (L 0).disc b (Fin.cons a Fin.elim0)).hom ≫
        (σ.value.transport (pushedPath L hL) (Fin.cons b (Fin.cons a Fin.elim0))).hom := by
    rw [← Category.assoc, T.comparisonAt_transport P b, Category.assoc, ← DiscValue.transport_trans,
      DiscValue.transport_homotopic _ (homotopic_pushedPath L hL)]
  have h₂ : (σ.value.transport (pushedPath L hL) (Fin.cons b (Fin.cons a Fin.elim0))).hom ≫
      (DiscValue.relabelAt (σ.relabel (Canon.swapFirst 0)) _ _).inv =
      (DiscValue.relabelAt (σ.relabel (Canon.swapFirst 0)) _
        (Fin.cons b (Fin.cons a Fin.elim0))).inv ≫ (σ.value.transport Q' _).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, σ.relabelAt_natural, Iso.inv_hom_id_assoc]
  have h₃ : (σ.value.transport Q' (Fin.cons a (Fin.cons b Fin.elim0))).hom ≫
      (σ.value.transport γ₁ _).inv ≫
        (DiscValue.fuseAt σ.fuse (L 1).disc (Fin.cons a (Fin.cons b Fin.elim0))).hom ≫
          (σ.value.transport P _).inv =
      (σ.value.transport γ₀ _).inv ≫
        (DiscValue.fuseAt σ.fuse (L 0).disc (Fin.cons a (Fin.cons b Fin.elim0))).hom := by
    rw [Iso.eq_inv_comp, ← reassoc_of% (DiscValue.transport_trans σ.value γ₀ Q'),
      ← DiscValue.transport_homotopic _ hm, DiscValue.transport_trans, Category.assoc,
      Iso.hom_inv_id_assoc, ← Category.assoc, Iso.comp_inv_eq]
    exact (σ.fuseAt_transport P _).symm
  exact tensor_moved h₁ h₂ h₃ (markedValue_moved L hL T a) (markedValue_moved L hL T (a ⊗ b))
    (σ.cast_transport Q' _)

end Moved

end JoiningIso

end FactorizationHomology.Bridge
