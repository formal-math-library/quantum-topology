/-
The cocone of families substituted in one disc in front of labelled bystanders.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Append
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.CastLaws

/-!
# The trailing cocone

For a family of `m + 1` discs and labels of all but the first, a family of discs of the half plane
has the value of the family substituted in the first disc, the bystanders following it.  The
operations act on the first discs, so these values form a cocone by the laws of the given one.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.trailValue`: the values.
* `HalfPlane.trail`: the cocone.
-/

open CategoryTheory Limits MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u vE uE

variable {m : ℕ}

/-- Substitution in the first disc of a fixed family. -/
def trailMap (e : Emb (Fin (m + 1))) (n : ℕ) :
    C(DiscEmbeddings orientation n, DiscEmbeddings orientation (m + n)) :=
  ⟨fun g => appendEmb m n (e, g), (appendEmb m n).continuous.comp
    (continuous_const.prodMk continuous_id)⟩

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  (σ : DiscCocone k A E orientation) (e : Emb (Fin (m + 1))) (Y : Fin m → A) {r : ℕ}

/-- The values at families in front of the bystanders. -/
def trailValue : DiscValue A E orientation := fun n =>
  FundamentalGroupoid.map (trailMap e n) ⋙ σ.value (m + n) ⋙
    (Functor.whiskeringLeft _ _ E).obj (appendRight n Y)

omit [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  [Preadditive A] in
/-- Renumbering the labels in front. -/
theorem append_relabel (τ : Equiv.Perm (Fin r)) (X : Fin r → A) (p : Fin (m + r)) :
    append (X ∘ τ) Y p = append X Y (appendPerm τ p) :=
  congrFun (append_comp_appendPerm X Y τ) p

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- Maps of labels renumbered in front. -/
theorem appendMap_relabel (τ : Equiv.Perm (Fin r)) {X X' : Fin r → A} (f : X ⟶ X') (p : Fin
    (m + r)) :
    appendMap (fun i => f (τ i)) (𝟙 Y) p ≫ eqToHom (append_relabel Y τ X' p) =
      eqToHom (append_relabel Y τ X p) ≫ appendMap f (𝟙 Y) (appendPerm τ p) := by
  have key : ∀ {p p' : Fin (m + r)} (h : p = p'), appendMap f (𝟙 Y) p =
      eqToHom (by rw [h]) ≫ appendMap f (𝟙 Y) p' ≫ eqToHom (by rw [h]) := fun h => by
    subst h
    simp
  refine forall_append (P := fun p => appendMap (fun i => f (τ i)) (𝟙 Y) p ≫
      eqToHom (append_relabel Y τ X' p) =
    eqToHom (append_relabel Y τ X p) ≫ appendMap f (𝟙 Y) (appendPerm τ p))
    (fun i => ?_) (fun j => ?_) p
  · have h₁ := (comp_eqToHom_iff _ _ _).1 (appendMap_front (fun l => f (τ l)) (𝟙 Y) i)
    have h₂ := (comp_eqToHom_iff _ _ _).1 (appendMap_front f (𝟙 Y) (τ i))
    rw [key (appendPerm_front τ i), h₂, h₁]
    simp
  · have h₁ := (comp_eqToHom_iff _ _ _).1 (appendMap_back (fun l => f (τ l)) (𝟙 Y) j)
    have h₂ := (comp_eqToHom_iff _ _ _).1 (appendMap_back f (𝟙 Y) j)
    rw [key (appendPerm_back τ j), h₂, h₁]
    simp

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- Merging in front. -/
theorem merge_appendMap {X X' : Fin (r + 2) → A} (f : X ⟶ X') :
    (DiscTuple.merge A (m + r)).map (appendMap (m := m) (n := r + 2) f (𝟙 Y)) =
      appendMap ((DiscTuple.merge A r).map f) (𝟙 Y) :=
  funext (Fin.cases rfl fun _ => rfl)

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The unit in front. -/
theorem addUnit_appendMap {X X' : Fin r → A} (f : X ⟶ X') :
    (DiscTuple.addUnit A (m + r)).map (appendMap (m := m) (n := r) f (𝟙 Y)) =
      appendMap ((DiscTuple.addUnit A r).map f) (𝟙 Y) :=
  funext (Fin.cases rfl fun _ => rfl)

/-- Renumbering in front, at one family. -/
def trailRelabelAt (τ : Equiv.Perm (Fin r)) (g : DiscEmbeddings orientation r) (X : Fin r → A) :
    σ.value.obj (trailMap e r ((DiscConfiguration.relabel τ).precomp g)) (append (X ∘ τ) Y) ≅
      σ.value.obj (trailMap e r g) (append X Y) :=
  σ.move (appendPerm τ) (appendEmb_relabel τ e g) (append_comp_appendPerm X Y τ)

/-- Splitting in front, at one family. -/
def trailFuseAt (g : DiscEmbeddings orientation (r + 1)) (X : Fin (r + 2) → A) :
    σ.value.obj (trailMap e (r + 2) ((DiscConfiguration.pair r).precomp g)) (append X Y) ≅
      σ.value.obj (trailMap e (r + 1) g) (append ((DiscTuple.merge A r).obj X) Y) :=
  σ.value.cast (appendEmb_pair e g) rfl ≪≫
    DiscValue.fuseAt σ.fuse _ (append (m := m) (n := r + 2) X Y)

/-- Forgetting in front, at one family. -/
def trailUnitAt (g : DiscEmbeddings orientation (r + 1)) (X : Fin r → A) :
    σ.value.obj (trailMap e r ((DiscConfiguration.drop r).precomp g)) (append X Y) ≅
      σ.value.obj (trailMap e (r + 1) g) (append (Fin.cons (𝟙_ A) X) Y) :=
  σ.value.cast (appendEmb_drop e g) rfl ≪≫ DiscValue.unitAt σ.unit _ (append X Y)

/-- Renumbering of the trailing values. -/
def trailRelabel (τ : Equiv.Perm (Fin r)) :
    FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ trailValue σ e Y r ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ) ≅ trailValue σ e Y r :=
  NatIso.ofComponents
    (fun g => NatIso.ofComponents (fun X => trailRelabelAt σ e Y τ g.as X) fun {X X'} f =>
      σ.move_natural (appendPerm τ) _ _ _ (appendMap f (𝟙 Y))
        (appendMap (fun i => f (τ i)) (𝟙 Y)) (appendMap_relabel Y τ f))
    fun {g g'} p => by
      induction p using Quotient.inductionOn with
      | _ p =>
        exact NatTrans.ext (funext fun X => congrArg Iso.hom
          (σ.transport_move (appendPerm τ) (p.map (trailMap e r).continuous)
            ((p.map (DiscConfiguration.relabel τ).precomp.continuous).map (trailMap e r).continuous)
            (fun t => appendEmb_relabel τ e (p t)) (appendEmb_relabel τ e g.as)
            (appendEmb_relabel τ e g'.as) (append_comp_appendPerm X Y τ)))

/-- Splitting of the trailing values. -/
def trailFuse (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ trailValue σ e Y (r + 2) ≅
      trailValue σ e Y (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r) :=
  NatIso.ofComponents
    (fun g => NatIso.ofComponents (fun X => trailFuseAt σ e Y g.as X) fun {X X'} f => by
      have h := (fuseOp σ (m + r)).natural (appendEmb_pair e g.as)
        (X := append (m := m) (n := r + 2) X Y) (Y := append (m := m) (n := r + 2) X' Y)
        (X' := append (m := m) (n := r + 1) ((DiscTuple.merge A r).obj X) Y)
        (Y' := append (m := m) (n := r + 1) ((DiscTuple.merge A r).obj X') Y) rfl rfl
        (appendMap f (𝟙 Y)) (appendMap ((DiscTuple.merge A r).map f) (𝟙 Y))
        ((Category.comp_id _).trans ((merge_appendMap Y f).trans (Category.id_comp _).symm))
      have key : ∀ {a b b' d c d' : E} (p : a ⟶ b) (q : b ⟶ b') (r : b' ⟶ d) (q' : a ⟶ c)
          (r' : c ⟶ d') (s : d' ⟶ d), p ≫ q ≫ r ≫ 𝟙 d = (q' ≫ r' ≫ 𝟙 d') ≫ s →
          p ≫ q ≫ r = (q' ≫ r') ≫ s := fun p q r q' r' s h => by simpa using h
      exact key _ _ _ _ _ _ h)
    fun {g g'} p => by
      induction p using Quotient.inductionOn with
      | _ p =>
        suffices h : ∀ X, σ.value.transport
            ((p.map (DiscConfiguration.pair r).precomp.continuous).map (trailMap e
                (r + 2)).continuous)
            (append X Y) ≪≫ trailFuseAt σ e Y g'.as X = trailFuseAt σ e Y g.as X ≪≫
              σ.value.transport (p.map (trailMap e (r + 1)).continuous)
                (append ((DiscTuple.merge A r).obj X) Y) from
          NatTrans.ext (funext fun X => congrArg Iso.hom (h X))
        intro X
        exact ((congrArg (_ ≪≫ ·) ((congrArg (_ ≪≫ ·) (Iso.trans_refl _)).symm)).trans
          ((fuseOp σ (m + r)).transport (p.map (trailMap e (r + 1)).continuous)
            ((p.map (DiscConfiguration.pair r).precomp.continuous).map (trailMap e
                (r + 2)).continuous)
            (fun t => appendEmb_pair e (p t)) (appendEmb_pair e g.as) (appendEmb_pair e g'.as)
            (X := append (m := m) (n := r + 2) X Y)
            (X' := append (m := m) (n := r + 1) ((DiscTuple.merge A r).obj X) Y) rfl)).trans
          (congrArg (· ≪≫ _) (congrArg (_ ≪≫ ·) (Iso.trans_refl _)))

/-- Forgetting in the trailing values. -/
def trailUnit (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ trailValue σ e Y r ≅
      trailValue σ e Y (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r) :=
  NatIso.ofComponents
    (fun g => NatIso.ofComponents (fun X => trailUnitAt σ e Y g.as X) fun {X X'} f => by
      have h := (unitOp σ (m + r)).natural (appendEmb_drop e g.as)
        (X := append X Y) (Y := append X' Y)
        (X' := append (m := m) (n := r + 1) ((DiscTuple.addUnit A r).obj X) Y)
        (Y' := append (m := m) (n := r + 1) ((DiscTuple.addUnit A r).obj X') Y) rfl rfl
        (appendMap f (𝟙 Y)) (appendMap ((DiscTuple.addUnit A r).map f) (𝟙 Y))
        ((Category.comp_id _).trans ((addUnit_appendMap Y f).trans (Category.id_comp _).symm))
      have key : ∀ {a b b' d c d' : E} (p : a ⟶ b) (q : b ⟶ b') (r : b' ⟶ d) (q' : a ⟶ c)
          (r' : c ⟶ d') (s : d' ⟶ d), p ≫ q ≫ r ≫ 𝟙 d = (q' ≫ r' ≫ 𝟙 d') ≫ s →
          p ≫ q ≫ r = (q' ≫ r') ≫ s := fun p q r q' r' s h => by simpa using h
      exact key _ _ _ _ _ _ h)
    fun {g g'} p => by
      induction p using Quotient.inductionOn with
      | _ p =>
        suffices h : ∀ X, σ.value.transport
            ((p.map (DiscConfiguration.drop r).precomp.continuous).map (trailMap e r).continuous)
            (append X Y) ≪≫ trailUnitAt σ e Y g'.as X = trailUnitAt σ e Y g.as X ≪≫
              σ.value.transport (p.map (trailMap e (r + 1)).continuous)
                (append ((DiscTuple.addUnit A r).obj X) Y) from
          NatTrans.ext (funext fun X => congrArg Iso.hom (h X))
        intro X
        exact ((congrArg (_ ≪≫ ·) ((congrArg (_ ≪≫ ·) (Iso.trans_refl _)).symm)).trans
          ((unitOp σ (m + r)).transport (p.map (trailMap e (r + 1)).continuous)
            ((p.map (DiscConfiguration.drop r).precomp.continuous).map (trailMap e r).continuous)
            (fun t => appendEmb_drop e (p t)) (appendEmb_drop e g.as) (appendEmb_drop e g'.as)
            (X := append X Y)
            (X' := append (m := m) (n := r + 1) ((DiscTuple.addUnit A r).obj X) Y) rfl)).trans
          (congrArg (· ≪≫ _) (congrArg (_ ≪≫ ·) (Iso.trans_refl _)))

/-- Splitting in the trailing values, at one family. -/
theorem fuseAt_trailFuse (g : DiscEmbeddings orientation (r + 1)) (X : Fin (r + 2) → A) :
    DiscValue.fuseAt (trailFuse σ e Y) g X = trailFuseAt σ e Y g X :=
  rfl

/-- A trailing cast is a cast. -/
theorem trailValue_cast {g g' : DiscEmbeddings orientation r} {X X' : Fin r → A} (hg : g = g')
    (hX : X = X') : (trailValue σ e Y).cast hg hX =
      σ.value.cast (congrArg (trailMap e r) hg) (congrArg (fun Z => append Z Y) hX) :=
  rfl

/-- A trailing cast and renumbering is a move in front. -/
theorem trailValue_move (τ : Equiv.Perm (Fin r)) {g g' : DiscEmbeddings orientation r}
    {X X' : Fin r → A} (hg : g' = (DiscConfiguration.relabel τ).precomp g) (hX : X' = X ∘ τ) :
    (trailValue σ e Y).cast hg hX ≪≫ DiscValue.relabelAt (trailRelabel σ e Y τ) g X =
      σ.move (appendPerm τ) ((congrArg (trailMap e r) hg).trans (appendEmb_relabel τ e g))
        ((congrArg (fun Z => append Z Y) hX).trans (append_comp_appendPerm X Y τ)) := by
  subst hg hX
  exact Iso.refl_trans _

/-- A trailing transport is a transport. -/
theorem trailValue_transport {g g' : DiscEmbeddings orientation r} (p : Path g g')
    (X : Fin r → A) : (trailValue σ e Y).transport p X =
      σ.value.transport (p.map (trailMap e r).continuous) (append X Y) :=
  Iso.ext rfl

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- An isomorphism of the first label in front of bystanders. -/
theorem append_consIso {a b : A} (f : a ≅ b) (T : Fin r → A) :
    (appendRight (r + 1) Y).mapIso (DiscTuple.consIso f T) =
      DiscTuple.consIso f (append T Y) := by
  refine Iso.ext (funext (Fin.cases rfl fun j => ?_))
  exact congrFun (appendMap_id T Y) j

/-- The identity renumbering in front. -/
theorem trail_relabel_one (g : DiscEmbeddings orientation r) (X : Fin r → A) :
    DiscValue.relabelAt (trailRelabel σ e Y 1) g X =
      (trailValue σ e Y).cast (DiscConfiguration.relabel_one_precomp g) rfl := by
  rw [trailValue_cast, σ.cast_eq_move]
  exact σ.move_congr appendPerm_one _ _

/-- Renumberings in front compose. -/
theorem trail_relabel_mul (τ τ' : Equiv.Perm (Fin r)) (g : DiscEmbeddings orientation r)
    (X : Fin r → A) : DiscValue.relabelAt (trailRelabel σ e Y (τ * τ')) g X =
      (trailValue σ e Y).cast (DiscConfiguration.relabel_mul_precomp τ τ' g) rfl ≪≫
        DiscValue.relabelAt (trailRelabel σ e Y τ') _ (X ∘ τ) ≪≫
        DiscValue.relabelAt (trailRelabel σ e Y τ) g X := by
  rw [trailValue_cast]
  show σ.move (appendPerm (τ * τ')) _ _ =
    σ.value.cast _ _ ≪≫ σ.move (appendPerm τ') _ _ ≪≫ σ.move (appendPerm τ) _ _
  exact ((σ.move_congr (appendPerm_mul τ τ') _ _).trans (σ.cast_move _ _ _ _).symm).trans
    (congrArg (fun f => _ ≪≫ f) (σ.move_trans _ _ _ _ _ _).symm)

/-- Renumbering passes splitting in front. -/
theorem trail_fuse_relabel (τ : Equiv.Perm (Fin r)) (g : DiscEmbeddings orientation (r + 1)) (X :
    Fin (r + 2) → A) :
    DiscValue.relabelAt (trailRelabel σ e Y (fixFirst (fixFirst τ))) _ X ≪≫ DiscValue.fuseAt
        (trailFuse σ e Y) g X =
      (trailValue σ e Y).cast (DiscConfiguration.pair_relabel τ g) rfl ≪≫
        DiscValue.fuseAt (trailFuse σ e Y) _ _ ≪≫
        (trailValue σ e Y).cast rfl (DiscTuple.merge_fixFirst τ X) ≪≫
        DiscValue.relabelAt (trailRelabel σ e Y (fixFirst τ)) g _ := by
  refine Eq.trans ?_ (congrArg (fun f => _ ≪≫ _ ≪≫ f)
    (trailValue_move σ e Y (fixFirst τ) _ _)).symm
  simp only [fuseAt_trailFuse, trailFuseAt]
  have h : appendPerm (m := m) (fixFirst (fixFirst τ)) = fixFirst (fixFirst (appendPerm τ)) :=
    (appendPerm_fixFirst _).trans (congrArg fixFirst (appendPerm_fixFirst τ))
  exact σ.fuse_relabel_cast (r := m + r) (τ := appendPerm τ) (eB := trailMap e _ g)
    (eB' := trailMap e _ ((DiscConfiguration.relabel (fixFirst τ)).precomp g)) h
    (appendPerm_fixFirst τ) (appendEmb_pair e g) (appendEmb_pair e _)
    (congrArg (trailMap e _) (DiscConfiguration.pair_relabel τ g)) _ _ _ _

/-- Renumbering passes forgetting in front. -/
theorem trail_unit_relabel (τ : Equiv.Perm (Fin r)) (g : DiscEmbeddings orientation (r + 1)) (X :
    Fin r → A) :
    DiscValue.relabelAt (trailRelabel σ e Y τ) _ X ≪≫ DiscValue.unitAt (trailUnit σ e Y) g X =
      (trailValue σ e Y).cast (DiscConfiguration.drop_relabel τ g) rfl ≪≫
        DiscValue.unitAt (trailUnit σ e Y) _ _ ≪≫
        (trailValue σ e Y).cast rfl (DiscTuple.addUnit_fixFirst τ X) ≪≫
        DiscValue.relabelAt (trailRelabel σ e Y (fixFirst τ)) g _ := by
  refine Eq.trans ?_ (congrArg (fun f => _ ≪≫ _ ≪≫ f)
    (trailValue_move σ e Y (fixFirst τ) _ _)).symm
  exact σ.unit_relabel_cast rfl (appendPerm_fixFirst τ) (appendEmb_drop e _) (appendEmb_drop e _)
    (congrArg (trailMap e _) (DiscConfiguration.drop_relabel τ g)) _ _ _ _

/-- Splittings in two discs in front commute. -/
theorem trail_fuse_fuse (g : DiscEmbeddings orientation (r + 2)) (a b c d : A) (T : Fin r → A) :
    DiscValue.fuseAt (trailFuse σ e Y) _ (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d T)))) ≪≫
      (trailValue σ e Y).cast rfl (X' := Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T)) ∘ swapOuter r)
        (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
      DiscValue.relabelAt (trailRelabel σ e Y (swapOuter r)) _ _ ≪≫
      DiscValue.fuseAt (trailFuse σ e Y) g (Fin.cons d (Fin.cons c (Fin.cons (a ⊗ b) T))) =
      (trailValue σ e Y).cast (DiscConfiguration.pair_pair g)
        (X' := Fin.cons d (Fin.cons c (Fin.cons b (Fin.cons a T))) ∘ reverseFour r)
        (DiscTuple.cons_reverseFour _ _ _ _ _) ≪≫
      DiscValue.relabelAt (trailRelabel σ e Y (reverseFour r)) _ _ ≪≫
      DiscValue.fuseAt (trailFuse σ e Y) _ _ ≪≫
      (trailValue σ e Y).cast rfl (X' := Fin.cons a (Fin.cons b (Fin.cons (d ⊗ c) T)) ∘ swapOuter r)
        (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
      DiscValue.relabelAt (trailRelabel σ e Y (swapOuter r)) _ _ ≪≫
      DiscValue.fuseAt (trailFuse σ e Y) _ _ ≪≫
      (trailValue σ e Y).cast rfl (X' := Fin.cons (d ⊗ c) (Fin.cons (a ⊗ b) T) ∘ swapFirst r)
        (DiscTuple.cons_swapFirst _ _ _) ≪≫
      DiscValue.relabelAt (trailRelabel σ e Y (swapFirst r)) g _ := by
  refine ((congrArg (fun f => _ ≪≫ f) ((Iso.trans_assoc _ _ _).symm.trans
    (congrArg (fun f => f ≪≫ _) (trailValue_move σ e Y (swapOuter _) _ _))))).trans ?_
  refine Eq.trans ?_ (Eq.symm ((Iso.trans_assoc _ _ _).symm.trans (congrArg₂ (fun f h => f ≪≫ h)
    (trailValue_move σ e Y (reverseFour _) _ _) (congrArg (fun h => _ ≪≫ h)
      ((Iso.trans_assoc _ _ _).symm.trans (congrArg₂ (fun f h => f ≪≫ h)
        (trailValue_move σ e Y (swapOuter _) _ _) (congrArg (fun h => _ ≪≫ h)
          (trailValue_move σ e Y (swapFirst _) _ _))))))))
  exact σ.fuse_fuse_cast (r := m + r) (eB := trailMap e _ g)
    (eS := trailMap e _ ((DiscConfiguration.relabel (swapFirst r)).precomp g))
    (appendPerm_swapOuter r) (appendPerm_reverseFour r) (appendPerm_swapFirst r)
    a b c d (append T Y) (appendEmb_pair e g)
    (appendEmb_relabel (swapOuter r) e ((DiscConfiguration.pair (r + 1)).precomp g))
    (appendEmb_pair e ((DiscConfiguration.relabel (swapOuter r)).precomp
      ((DiscConfiguration.pair (r + 1)).precomp g)))
    (appendEmb_relabel (swapFirst r) e g)
    (appendEmb_pair e ((DiscConfiguration.relabel (swapFirst r)).precomp g))
    (appendEmb_relabel (swapOuter r) e ((DiscConfiguration.pair (r + 1)).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp g)))
    (appendEmb_pair e ((DiscConfiguration.relabel (swapOuter r)).precomp
      ((DiscConfiguration.pair (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp g)))) _ _ _ _ _

/-- Two forgettings in front commute. -/
theorem trail_unit_unit (g : DiscEmbeddings orientation (r + 2)) (T : Fin r → A) :
    DiscValue.unitAt (trailUnit σ e Y) _ T ≪≫ DiscValue.unitAt (trailUnit σ e Y) g _ =
      (trailValue σ e Y).cast (DiscConfiguration.drop_drop g) rfl ≪≫
        DiscValue.unitAt (trailUnit σ e Y) _ T ≪≫ DiscValue.unitAt (trailUnit σ e Y) _ _ ≪≫
        (trailValue σ e Y).cast rfl
          (X' := Fin.cons (𝟙_ A) (Fin.cons (𝟙_ A) T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (trailRelabel σ e Y (swapFirst r)) g _ := by
  refine Eq.trans ?_ (congrArg (fun f => _ ≪≫ _ ≪≫ _ ≪≫ f)
    (trailValue_move σ e Y (swapFirst _) _ _)).symm
  exact σ.unit_unit_cast (r := m + r) (eB := trailMap e _ g) (appendPerm_swapFirst r) (append T Y)
    (appendEmb_drop e g) (appendEmb_drop e ((DiscConfiguration.drop (r + 1)).precomp g))
    (appendEmb_relabel (swapFirst r) e g)
    (appendEmb_drop e ((DiscConfiguration.relabel (swapFirst r)).precomp g))
    (appendEmb_drop e ((DiscConfiguration.drop (r + 1)).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp g)))
    (congrArg (trailMap e _) (DiscConfiguration.drop_drop g)) _

/-- Splitting and forgetting in front commute. -/
theorem trail_fuse_unit (g : DiscEmbeddings orientation (r + 2)) (a b : A) (T : Fin r → A) :
    DiscValue.fuseAt (trailFuse σ e Y) _ (Fin.cons a (Fin.cons b T)) ≪≫ DiscValue.unitAt
        (trailUnit σ e Y) _ _ ≪≫
        (trailValue σ e Y).cast rfl
          (X' := Fin.cons (a ⊗ b) (Fin.cons (𝟙_ A) T) ∘ swapFirst r)
            (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (trailRelabel σ e Y (swapFirst r)) g _ =
      (trailValue σ e Y).cast (DiscConfiguration.pair_drop g)
          (X' := Fin.cons b (Fin.cons a T) ∘ swapFirst r) (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (trailRelabel σ e Y (swapFirst r)) _ _ ≪≫ DiscValue.unitAt
            (trailUnit σ e Y) _ _ ≪≫
        (trailValue σ e Y).cast rfl
          (X' := Fin.cons a (Fin.cons b (Fin.cons (𝟙_ A) T)) ∘ swapOuter r)
            (DiscTuple.cons_swapOuter _ _ _ _) ≪≫
        DiscValue.relabelAt (trailRelabel σ e Y (swapOuter r)) _ _ ≪≫
        DiscValue.fuseAt (trailFuse σ e Y) g (Fin.cons a (Fin.cons b (Fin.cons (𝟙_ A) T))) := by
  refine ((congrArg (fun f => _ ≪≫ _ ≪≫ f) (trailValue_move σ e Y (swapFirst _) _ _))).trans
    (Eq.trans ?_ (Eq.symm ((Iso.trans_assoc _ _ _).symm.trans (congrArg₂ (fun f h => f ≪≫ _ ≪≫ h)
      (trailValue_move σ e Y (swapFirst _) _ _) ((Iso.trans_assoc _ _ _).symm.trans
        (congrArg (fun f => f ≪≫ _) (trailValue_move σ e Y (swapOuter _) _ _)))))))
  exact σ.fuse_unit_cast (r := m + r) (eB := trailMap e _ g) (appendPerm_swapOuter r)
    (appendPerm_swapFirst r) a b (append T Y)
    (appendEmb_relabel (swapFirst r) e g)
    (appendEmb_drop e ((DiscConfiguration.relabel (swapFirst r)).precomp g))
    (appendEmb_pair e ((DiscConfiguration.drop (r + 1)).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp g)))
    (appendEmb_pair e g)
    (appendEmb_relabel (swapOuter r) e ((DiscConfiguration.pair (r + 1)).precomp g))
    (appendEmb_drop e ((DiscConfiguration.relabel (swapOuter r)).precomp
      ((DiscConfiguration.pair (r + 1)).precomp g))) _ _ _ _

/-- The associator in front. -/
theorem trail_fuse_assoc (g : DiscEmbeddings orientation (r + 1)) (a b c : A) (T : Fin r → A) :
    DiscValue.fuseAt (trailFuse σ e Y) _ (Fin.cons a (Fin.cons b (Fin.cons c T))) ≪≫
        DiscValue.fuseAt (trailFuse σ e Y) g (Fin.cons (a ⊗ b) (Fin.cons c T)) ≪≫
        (trailValue σ e Y).mapIso g (DiscTuple.consIso (α_ a b c) T) =
      (trailValue σ e Y).transportMotion (DiscMotion.assoc r) g (DiscMotion.assoc_zero g)
          (DiscMotion.assoc_one g) _ ≪≫
        (trailValue σ e Y).cast rfl
          (X' := Fin.cons b (Fin.cons c (Fin.cons a T)) ∘ rotateThree r)
            (DiscTuple.cons_rotateThree _ _ _ _) ≪≫
        DiscValue.relabelAt (trailRelabel σ e Y (rotateThree r)) _ _ ≪≫
        DiscValue.fuseAt (trailFuse σ e Y) _ _ ≪≫
        (trailValue σ e Y).cast rfl (X' := Fin.cons a (Fin.cons (b ⊗ c) T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (trailRelabel σ e Y (swapFirst r)) _ _ ≪≫
        DiscValue.fuseAt (trailFuse σ e Y) g (Fin.cons a (Fin.cons (b ⊗ c) T)) := by
  refine Eq.trans ?_ (congrArg (fun f => _ ≪≫ f) (Eq.symm ((Iso.trans_assoc _ _ _).symm.trans
    (congrArg₂ (fun f h => f ≪≫ _ ≪≫ h) (trailValue_move σ e Y (rotateThree _) _ _)
      ((Iso.trans_assoc _ _ _).symm.trans (congrArg (fun f => f ≪≫ _)
        (trailValue_move σ e Y (swapFirst _) _ _)))))))
  rw [DiscValue.transportMotion, trailValue_transport]
  exact σ.fuse_assoc_cast (r := m + r) (eB := trailMap e _ g) (appendPerm_rotateThree r)
    (appendPerm_swapFirst r) a b c (append T Y) (appendEmb_pair e g)
    (appendEmb_pair e ((DiscConfiguration.pair r).precomp g)) (appendEmb_pair e g)
    (appendEmb_relabel (swapFirst r) e ((DiscConfiguration.pair r).precomp g))
    (appendEmb_pair e ((DiscConfiguration.relabel (swapFirst r)).precomp
      ((DiscConfiguration.pair r).precomp g)))
    (((DiscMotion.assoc r).path g (DiscMotion.assoc_zero g) (DiscMotion.assoc_one g)).map
      (trailMap e _).continuous)
    (fun t => appendEmb_assoc e g t) _ (append_consIso Y _ T) _ _

/-- The left unitor in front. -/
theorem trail_fuse_unit_left (g : DiscEmbeddings orientation (r + 1)) (a : A) (T : Fin r → A) :
    DiscValue.unitAt (trailUnit σ e Y) _ (Fin.cons a T) ≪≫
        DiscValue.fuseAt (trailFuse σ e Y) g (Fin.cons (𝟙_ A) (Fin.cons a T)) ≪≫
        (trailValue σ e Y).mapIso g (DiscTuple.consIso (λ_ a) T) =
      (trailValue σ e Y).transportMotion (DiscMotion.grow r 1 norm_one) g
        (DiscMotion.grow_one_zero g) (DiscMotion.grow_one 1 norm_one g) _ := by
  rw [DiscValue.transportMotion, trailValue_transport]
  exact (σ.grow_left_cast (r := m + r) (eB := trailMap e _ g) a (append T Y) (appendEmb_pair e g)
    (appendEmb_drop e ((DiscConfiguration.pair r).precomp g)) rfl
    (((DiscMotion.grow r 1 norm_one).path g (DiscMotion.grow_one_zero g)
      (DiscMotion.grow_one 1 norm_one g)).map (trailMap e _).continuous)
    (fun t => appendEmb_grow 1 norm_one e g t) (append_consIso Y _ T)).trans (Iso.trans_refl _)

/-- The right unitor in front. -/
theorem trail_fuse_unit_right (g : DiscEmbeddings orientation (r + 1)) (a : A) (T : Fin r → A) :
    DiscValue.unitAt (trailUnit σ e Y) _ (Fin.cons a T) ≪≫
        (trailValue σ e Y).cast rfl
          (X' := Fin.cons a (Fin.cons (𝟙_ A) T) ∘ swapFirst r) (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (trailRelabel σ e Y (swapFirst r)) _ _ ≪≫
        DiscValue.fuseAt (trailFuse σ e Y) g (Fin.cons a (Fin.cons (𝟙_ A) T)) ≪≫
        (trailValue σ e Y).mapIso g (DiscTuple.consIso (ρ_ a) T) =
      (trailValue σ e Y).transportMotion (DiscMotion.grow r (-1) (by simp)) g
        (DiscMotion.grow_neg_one_zero g) (DiscMotion.grow_one (-1) (by simp) g) _ := by
  refine (congrArg (fun f => _ ≪≫ f) ((Iso.trans_assoc _ _ _).symm.trans
    (congrArg (fun f => f ≪≫ _) (trailValue_move σ e Y (swapFirst _) _ _)))).trans ?_
  rw [DiscValue.transportMotion, trailValue_transport]
  exact (σ.grow_right_cast (r := m + r) (eB := trailMap e _ g) (appendPerm_swapFirst r) a
    (append T Y) (appendEmb_pair e g)
    (appendEmb_relabel (swapFirst r) e ((DiscConfiguration.pair r).precomp g))
    (appendEmb_drop e ((DiscConfiguration.relabel (swapFirst r)).precomp
      ((DiscConfiguration.pair r).precomp g))) rfl
    (((DiscMotion.grow r (-1) (by simp)).path g (DiscMotion.grow_neg_one_zero g)
      (DiscMotion.grow_one (-1) (by simp) g)).map (trailMap e _).continuous)
    (fun t => appendEmb_grow (-1) (by simp) e g t)
    (append_consIso Y _ T) _).trans (Iso.trans_refl _)

/-- The braiding in front. -/
theorem trail_fuse_braiding (g : DiscEmbeddings orientation (r + 1)) (a b : A) (T : Fin r → A) :
    DiscValue.fuseAt (trailFuse σ e Y) g (Fin.cons a (Fin.cons b T)) ≪≫
        (trailValue σ e Y).mapIso g (DiscTuple.consIso (β_ a b) T) =
      (trailValue σ e Y).transportMotion (DiscMotion.halfTurn r) g (DiscMotion.halfTurn_zero g)
          (DiscMotion.halfTurn_one g) _ ≪≫
        (trailValue σ e Y).cast rfl (X' := Fin.cons b (Fin.cons a T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (trailRelabel σ e Y (swapFirst r)) _ _ ≪≫
        DiscValue.fuseAt (trailFuse σ e Y) g (Fin.cons b (Fin.cons a T)) := by
  refine Eq.trans ?_ (congrArg (fun f => _ ≪≫ f) ((Iso.trans_assoc _ _ _).symm.trans
    (congrArg (fun f => f ≪≫ _) (trailValue_move σ e Y (swapFirst _) _ _)))).symm
  rw [DiscValue.transportMotion, trailValue_transport]
  exact σ.halfTurn_cast (r := m + r) (eB := trailMap e _ g) (appendPerm_swapFirst r) a b
    (append T Y) (appendEmb_pair e g) (appendEmb_pair e g)
    (((DiscMotion.halfTurn r).path g (DiscMotion.halfTurn_zero g)
      (DiscMotion.halfTurn_one g)).map (trailMap e _).continuous)
    (fun t => appendEmb_halfTurn e g t) _ (append_consIso Y _ T) _

/-- The twist in front. -/
theorem trail_turn_twist (g : DiscEmbeddings orientation (r + 1)) (a : A) (T : Fin r → A) :
       (trailValue σ e Y).transportMotion (DiscMotion.fullTurn r) g (DiscMotion.fullTurn_zero g)
        (DiscMotion.fullTurn_one g) (Fin.cons a T) =
      (trailValue σ e Y).mapIso g (DiscTuple.consIso (BalancedBraided.twist a) T) := by
  rw [DiscValue.transportMotion, trailValue_transport]
  exact σ.fullTurn_cast (r := m + r) (eB := trailMap e _ g) a (append T Y)
    (((DiscMotion.fullTurn r).path g (DiscMotion.fullTurn_zero g)
      (DiscMotion.fullTurn_one g)).map (trailMap e _).continuous)
    (fun t => appendEmb_fullTurn e g t) (append_consIso Y _ T)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- Changing an entry in front of bystanders. -/
theorem update_append (X : Fin r → A) (i : Fin r) (x : A) (p : Fin (m + r)) :
    (DiscTuple.update (append X Y) (front i)).obj x p = append ((DiscTuple.update X i).obj x) Y p :=
  forall_append (P := fun p => (DiscTuple.update (append X Y) (front i)).obj x p =
      append ((DiscTuple.update X i).obj x) Y p)
    (fun l => by by_cases h : l = i <;>
      simp [DiscTuple.update, append_front, h, injective_front.ne_iff])
    (fun j => by
      have h : back (n := r) j ≠ front i := fun h => Sum.inr_ne_inl
        ((appendEquiv m r).injective (a₁ := Sum.inr j) (a₂ := Sum.inl i) h)
      simp [DiscTuple.update, append_back, h])
    p

/-- Changing an entry in front is changing it in the tuple in front. -/
def updateAppendIso (X : Fin r → A) (i : Fin r) :
    DiscTuple.update (append X Y) (front i) ≅ DiscTuple.update X i ⋙ appendRight r Y :=
  NatIso.ofComponents (fun x => Pi.isoMk fun p => eqToIso (update_append Y X i x p))
    fun {x y} f => funext <| forall_append
      (fun l => by
        show _ ≫ eqToHom (update_append Y X i y _) =
          eqToHom (update_append Y X i x _) ≫ appendMap _ (𝟙 Y) (front l)
        rw [(comp_eqToHom_iff _ _ _).1 (appendMap_front ((DiscTuple.update X i).map f) (𝟙 Y) l)]
        by_cases h : l = i
        · subst h
          simp [DiscTuple.update]
          have key : ∀ {a b c a' b' d' : A} (p : a = x) (q : y = b) (q' : b = c) (p' : a = a')
              (r : a' = b') (r' : b' = x) (s : y = d') (s' : d' = c),
              eqToHom p ≫ f ≫ eqToHom q ≫ eqToHom q' =
                eqToHom p' ≫ eqToHom r ≫ eqToHom r' ≫ f ≫ eqToHom s ≫ eqToHom s' := by
            intros
            subst_vars
            simp
          exact key _ _ _ _ _ _ _ _
        · simp [DiscTuple.update, h, injective_front.eq_iff]
          exact (eqToHom_trans _ _).trans (((congrArg (fun g => _ ≫ g) ((congrArg (fun g => _ ≫ g)
            (eqToHom_trans _ _)).trans (eqToHom_trans _ _))).trans (eqToHom_trans _ _)).symm))
      (fun j => by
        show _ ≫ eqToHom (update_append Y X i y _) =
          eqToHom (update_append Y X i x _) ≫ appendMap _ (𝟙 Y) (back j)
        rw [(comp_eqToHom_iff _ _ _).1 (appendMap_back ((DiscTuple.update X i).map f) (𝟙 Y) j)]
        have h : back (n := r) j ≠ front i := fun h => Sum.inr_ne_inl
          ((appendEquiv m r).injective (a₁ := Sum.inr j) (a₂ := Sum.inl i) h)
        simp [DiscTuple.update, h]
        exact (eqToHom_trans _ _).trans (((congrArg (fun g => _ ≫ g)
          (eqToHom_trans _ _)).trans (eqToHom_trans _ _)).symm))

/-- The trailing cocone. -/
def trail : DiscCocone k A E orientation where
  value := trailValue σ e Y
  relabel := trailRelabel σ e Y
  fuse := trailFuse σ e Y
  unit := trailUnit σ e Y
  preservesColimits g X i :=
    haveI := σ.preservesColimits (trailMap e _ g) (append X Y) (front i)
    preservesColimits_of_natIso
      (Functor.isoWhiskerRight (updateAppendIso Y X i) ((σ.value _).obj ⟨trailMap e _ g⟩))
  additive g X i :=
    haveI := σ.additive (trailMap e _ g) (append X Y) (front i)
    Functor.additive_of_iso
      (Functor.isoWhiskerRight (updateAppendIso Y X i) ((σ.value _).obj ⟨trailMap e _ g⟩))
  linear g X i :=
    haveI := σ.additive (trailMap e _ g) (append X Y) (front i)
    haveI := σ.linear (trailMap e _ g) (append X Y) (front i)
    haveI : (DiscTuple.update X i ⋙ (trailValue σ e Y _).obj ⟨g⟩).Additive :=
      Functor.additive_of_iso
        (Functor.isoWhiskerRight (updateAppendIso Y X i) ((σ.value _).obj ⟨trailMap e _ g⟩))
    Functor.linear_of_iso k
      (Functor.isoWhiskerRight (updateAppendIso Y X i) ((σ.value _).obj ⟨trailMap e _ g⟩))
  relabel_one := trail_relabel_one σ e Y
  relabel_mul := trail_relabel_mul σ e Y
  fuse_relabel := trail_fuse_relabel σ e Y
  unit_relabel := trail_unit_relabel σ e Y
  fuse_fuse := trail_fuse_fuse σ e Y
  unit_unit := trail_unit_unit σ e Y
  fuse_unit := trail_fuse_unit σ e Y
  fuse_assoc := trail_fuse_assoc σ e Y
  fuse_unit_left := trail_fuse_unit_left σ e Y
  fuse_unit_right := trail_fuse_unit_right σ e Y
  fuse_braiding := trail_fuse_braiding σ e Y
  turn_twist := trail_turn_twist σ e Y

end FactorizationHomology.Bridge.HalfPlane

end
