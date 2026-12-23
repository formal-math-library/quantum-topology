/-
Values of families of discs on the half plane indexed by finite types.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Families
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.MovedLaws

/-!
# Values at families indexed by finite types

A cocone gives values to numbered families of discs.  Numbering a family indexed by a finite type
gives it a value, the same up to the renumbering isomorphisms for every numbering; an operation on
numbered families acts at any numberings compatible with it.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.value σ K`: the values at families indexed by `K`.
* `HalfPlane.atNumbering`: the value computed with a numbering.
* `HalfPlane.reindex`: the comparison along a bijection of index sets.
* `HalfPlane.NaturalOp`: splitting and forgetting, natural in labels and paths.
* `HalfPlane.opAt`: an operation at given numberings.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u vE uE

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  (σ : DiscCocone k A E orientation)

variable {r r' r'' : ℕ}

/-- Renumbering on the half plane is selecting along the permutation. -/
theorem relabel_precomp_eq_select (τ : Equiv.Perm (Fin r)) (e : Emb (Fin r)) :
    (DiscConfiguration.relabel τ).precomp (o := orientation) e = Emb.select τ τ.injective e :=
  Emb.ext' fun i z => congrArg e.1 (by simp [DiscConfiguration.toFun, DiscConfiguration.relabel])

/-- The renumbering along a bijection between numbers of discs. -/
def renumber (τ : Fin r' ≃ Fin r) {e : Emb (Fin r)} {e' : Emb (Fin r')}
    {X : Fin r → A} {X' : Fin r' → A} (he : e' = Emb.select τ τ.injective e) (hX : X' = X ∘ τ) :
    σ.value.obj e' X' ≅ σ.value.obj e X := by
  obtain rfl : r' = r := Fin.equiv_iff_eq.1 ⟨τ⟩
  exact σ.move τ (he.trans (relabel_precomp_eq_select τ e).symm) hX

/-- Renumbering by a permutation is a move. -/
theorem renumber_eq_move (τ : Equiv.Perm (Fin r)) {e e' : Emb (Fin r)} {X X' : Fin r → A}
    (he : e' = Emb.select τ τ.injective e) (hX : X' = X ∘ τ) :
    renumber σ τ he hX = σ.move τ (he.trans (relabel_precomp_eq_select τ e).symm) hX :=
  rfl

/-- Renumbering along equal bijections. -/
theorem renumber_congr {τ τ' : Fin r' ≃ Fin r} (h : τ = τ') {e : Emb (Fin r)} {e' : Emb (Fin r')}
    {X : Fin r → A} {X' : Fin r' → A} (he : e' = Emb.select τ τ.injective e) (hX : X' = X ∘ τ) :
    renumber σ τ he hX = renumber σ τ' (h ▸ he) (h ▸ hX) := by
  subst h
  rfl

/-- Not renumbering does nothing. -/
theorem renumber_refl {e : Emb (Fin r)} {X : Fin r → A}
    (he : e = Emb.select (Equiv.refl (Fin r)) (Equiv.refl (Fin r)).injective e)
    (hX : X = X ∘ Equiv.refl (Fin r)) : renumber σ (Equiv.refl (Fin r)) he hX = Iso.refl _ :=
  σ.move_one _ _

/-- Renumberings compose. -/
theorem renumber_trans (τ' : Fin r'' ≃ Fin r') (τ : Fin r' ≃ Fin r) {e : Emb (Fin r)}
    {e' : Emb (Fin r')} {e'' : Emb (Fin r'')} {X : Fin r → A} {X' : Fin r' → A}
    {X'' : Fin r'' → A} (he' : e'' = Emb.select τ' τ'.injective e') (hX' : X'' = X' ∘ τ')
    (he : e' = Emb.select τ τ.injective e) (hX : X' = X ∘ τ) :
    renumber σ τ' he' hX' ≪≫ renumber σ τ he hX = renumber σ (τ'.trans τ)
      (he'.trans (by rw [he]; rfl)) (hX'.trans (by rw [hX]; rfl)) := by
  obtain rfl : r'' = r' := Fin.equiv_iff_eq.1 ⟨τ'⟩
  obtain rfl : r'' = r := Fin.equiv_iff_eq.1 ⟨τ⟩
  exact σ.move_trans τ' τ _ _ _ _

/-- Renumbering is natural in the labels. -/
theorem renumber_natural (τ : Fin r' ≃ Fin r) {e : Emb (Fin r)} {e' : Emb (Fin r')}
    {X Y : Fin r → A} {X' Y' : Fin r' → A} (he : e' = Emb.select τ τ.injective e)
    (hX : X' = X ∘ τ) (hY : Y' = Y ∘ τ) (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : ∀ i, g i ≫ eqToHom (congrFun hY i) = eqToHom (congrFun hX i) ≫ f (τ i)) :
    ((σ.value r').obj ⟨e'⟩).map g ≫ (renumber σ τ he hY).hom =
      (renumber σ τ he hX).hom ≫ ((σ.value r).obj ⟨e⟩).map f := by
  obtain rfl : r' = r := Fin.equiv_iff_eq.1 ⟨τ⟩
  exact σ.move_natural τ _ hX hY f g h

/-- Renumbering commutes with transport along isotopies renumbered alike. -/
theorem renumber_transport (τ : Fin r' ≃ Fin r) {e f : Emb (Fin r)} {e' f' : Emb (Fin r')}
    {X : Fin r → A} {X' : Fin r' → A} (p : Path e f) (q : Path e' f')
    (h : ∀ t, q t = Emb.select τ τ.injective (p t))
    (he : e' = Emb.select τ τ.injective e) (hf : f' = Emb.select τ τ.injective f)
    (hX : X' = X ∘ τ) :
    σ.value.transport q X' ≪≫ renumber σ τ hf hX =
      renumber σ τ he hX ≪≫ σ.value.transport p X := by
  obtain rfl : r' = r := Fin.equiv_iff_eq.1 ⟨τ⟩
  exact σ.transport_move τ p q (fun t => (h t).trans (relabel_precomp_eq_select τ (p t)).symm) _ _ hX

/-- Renumberings slide over an operation between casts. -/
theorem slide_cast {n m : ℕ} (O : σ.Operation n m) {α : Equiv.Perm (Fin n)}
    {β : Equiv.Perm (Fin m)} (h : O.Slides α β) {eL eL' : Emb (Fin n)} {eR eR' : Emb (Fin m)}
    {XL XL' : Fin n → A} {XR XR' : Fin m → A} (he : eL = O.config.precomp eR)
    (hX : O.label XL = XR) (he₂ : eL' = O.config.precomp eR') (hX₂ : O.label XL' = XR')
    (hL : eL' = Emb.select α α.injective eL) (hL' : XL' = XL ∘ α)
    (hR : eR' = Emb.select β β.injective eR) (hR' : XR' = XR ∘ β) :
    σ.value.cast he₂ rfl ≪≫ O.app eR' XL' ≪≫ σ.value.cast rfl hX₂ ≪≫ renumber σ β hR hR' =
      renumber σ α hL hL' ≪≫ σ.value.cast he rfl ≪≫ O.app eR XL ≪≫ σ.value.cast rfl hX := by
  subst he hX he₂ hX₂
  refine (Iso.refl_trans _).trans ((congrArg (O.app eR' XL' ≪≫ ·) (Iso.refl_trans _)).trans
    ((h.move (hR.trans (relabel_precomp_eq_select β eR).symm) hL'
      (hL.trans (relabel_precomp_eq_select α _).symm) hR').symm.trans ?_))
  exact congrArg (renumber σ α hL hL' ≪≫ ·)
    ((Iso.trans_refl (O.app eR XL)).symm.trans (Iso.refl_trans _).symm)

/-- An operation natural in the labels and in isotopies. -/
structure NaturalOp (n m : ℕ) where
  /-- The configuration of the smaller discs. -/
  config : DiscConfiguration n m
  /-- The labels of the larger discs. -/
  label : (Fin n → A) ⥤ (Fin m → A)
  /-- The isomorphisms of the values. -/
  iso : FundamentalGroupoid.map config.precomp ⋙ σ.value n ≅
    σ.value m ⋙ (Functor.whiskeringLeft _ _ E).obj label

variable {σ} in
/-- The operation of a natural one. -/
abbrev NaturalOp.op {n m : ℕ} (O : NaturalOp σ n m) : σ.Operation n m :=
  ⟨O.config, O.label.obj, fun e X => (O.iso.app ⟨e⟩).app X⟩

/-- Splitting the first disc. -/
def fuseOp (r : ℕ) : NaturalOp σ (r + 2) (r + 1) :=
  ⟨DiscConfiguration.pair r, DiscTuple.merge A r, σ.fuse r⟩

/-- Forgetting the first disc. -/
def unitOp (r : ℕ) : NaturalOp σ r (r + 1) :=
  ⟨DiscConfiguration.drop r, DiscTuple.addUnit A r, σ.unit r⟩

variable {σ} in
/-- A natural operation commutes with maps of labels, between casts. -/
theorem NaturalOp.natural {n m : ℕ} (O : NaturalOp σ n m) {eL : Emb (Fin n)}
    {eR : Emb (Fin m)} (he : eL = O.config.precomp eR) {X Y : Fin n → A} {X' Y' : Fin m → A}
    (hX : O.label.obj X = X') (hY : O.label.obj Y = Y') (g : X ⟶ Y) (f : X' ⟶ Y')
    (h : O.label.map g ≫ eqToHom hY = eqToHom hX ≫ f) :
    ((σ.value n).obj ⟨eL⟩).map g ≫ (σ.value.cast he rfl ≪≫ O.op.app eR Y ≪≫
        σ.value.cast rfl hY).hom =
      (σ.value.cast he rfl ≪≫ O.op.app eR X ≪≫ σ.value.cast rfl hX).hom ≫
        ((σ.value m).obj ⟨eR⟩).map f := by
  subst he hX hY
  obtain rfl : f = O.label.map g := by simpa using h.symm
  have key : ∀ {a b c d : E} (p : a ⟶ b) (q : b ⟶ d) (r : a ⟶ c) (s : c ⟶ d),
      p ≫ q = r ≫ s → p ≫ 𝟙 b ≫ q ≫ 𝟙 d = (𝟙 a ≫ r ≫ 𝟙 c) ≫ s := fun p q r s h => by
    simp [h]
  exact key _ _ _ _ ((O.iso.hom.app ⟨eR⟩).naturality g)

variable {σ} in
/-- A natural operation commutes with transport, between casts. -/
theorem NaturalOp.transport {n m : ℕ} (O : NaturalOp σ n m) {eL fL : Emb (Fin n)}
    {eR fR : Emb (Fin m)} (p : Path eR fR) (q : Path eL fL)
    (hq : ∀ t, q t = O.config.precomp (p t)) (he : eL = O.config.precomp eR)
    (hf : fL = O.config.precomp fR) {X : Fin n → A} {X' : Fin m → A} (hX : O.label.obj X = X') :
    σ.value.transport q X ≪≫ σ.value.cast hf rfl ≪≫ O.op.app fR X ≪≫ σ.value.cast rfl hX =
      (σ.value.cast he rfl ≪≫ O.op.app eR X ≪≫ σ.value.cast rfl hX) ≪≫
        σ.value.transport p X' := by
  subst he hf hX
  obtain rfl : q = p.map O.config.precomp.continuous := Path.ext (funext hq)
  refine Iso.ext ?_
  have key : ∀ {a b c d : E} (p : a ⟶ b) (q : b ⟶ d) (r : a ⟶ c) (s : c ⟶ d),
      p ≫ q = r ≫ s → p ≫ 𝟙 b ≫ q ≫ 𝟙 d = (𝟙 a ≫ r ≫ 𝟙 c) ≫ s := fun p q r s h => by
    simp [h]
  exact key _ _ _ _ (congr_app (O.iso.hom.naturality (X := FundamentalGroupoid.mk eR)
    (Y := FundamentalGroupoid.mk fR) (Path.Homotopic.Quotient.mk p)) X)

section FiniteIndex

variable {K L N : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K] [TopologicalSpace L]
  [DiscreteTopology L] [Finite L] [TopologicalSpace N] [DiscreteTopology N] [Finite N]

/-- A chosen numbering. -/
def numbering (K : Type) [Finite K] : Fin (Nat.card K) ≃ K :=
  (Finite.equivFin K).symm

/-- A family numbered. -/
abbrev numbered (q : Fin r ≃ K) : C(Emb K, Emb (Fin r)) :=
  Emb.select q q.injective

variable (K) in
/-- The values at families indexed by a finite type. -/
def value : FundamentalGroupoid (Emb K) ⥤ (K → A) ⥤ E :=
  FundamentalGroupoid.map (numbered (numbering K)) ⋙ σ.value (Nat.card K) ⋙
    (Functor.whiskeringLeft _ _ E).obj (Pi.comap (fun _ : K => A) (numbering K))

/-- The value at a family and objects in it. -/
abbrev valueObj (e : Emb K) (X : K → A) : E :=
  ((value σ K).obj ⟨e⟩).obj X

/-- Transport of values along a path. -/
def valueTransport {e e' : Emb K} (p : Path e e') (X : K → A) :
    valueObj σ e X ≅ valueObj σ e' X :=
  σ.value.transport (p.map (numbered (numbering K)).continuous) (X ∘ numbering K)

/-- The value computed with a numbering. -/
def atNumbering (q : Fin r ≃ K) (e : Emb K) (X : K → A) :
    σ.value.obj (numbered q e) (X ∘ q) ≅ valueObj σ e X :=
  renumber σ (q.trans (numbering K).symm)
    (Emb.ext' fun i z => congrArg (fun j => e.1 (j, z)) ((numbering K).apply_symm_apply (q i)).symm)
    (funext fun i => congrArg X ((numbering K).apply_symm_apply (q i)).symm)

/-- Changing the numbering. -/
theorem renumber_atNumbering (τ : Fin r' ≃ Fin r) (q : Fin r ≃ K) (e : Emb K) (X : K → A) :
    renumber σ τ (e' := numbered (τ.trans q) e) (X' := X ∘ (τ.trans q)) rfl rfl ≪≫
        atNumbering σ q e X = atNumbering σ (τ.trans q) e X :=
  renumber_trans σ τ _ _ _ _ _

/-- The value computed with a numbering is natural in the labels. -/
theorem atNumbering_natural (q : Fin r ≃ K) (e : Emb K) {X Y : K → A} (f : X ⟶ Y) :
    ((σ.value r).obj ⟨numbered q e⟩).map (fun i => f (q i)) ≫ (atNumbering σ q e Y).hom =
      (atNumbering σ q e X).hom ≫ ((value σ K).obj ⟨e⟩).map f := by
  refine renumber_natural σ _ _ _ _ (fun i => f ((numbering K) i)) _ fun i => ?_
  have key : ∀ {j j' : K} (h : j = j'), f j ≫ eqToHom (congrArg Y h) =
      eqToHom (congrArg X h) ≫ f j' := fun h => by subst h; simp
  exact key ((numbering K).apply_symm_apply (q i)).symm

/-- The value computed with a numbering commutes with transport. -/
theorem atNumbering_transport (q : Fin r ≃ K) {e e' : Emb K} (p : Path e e') (X : K → A) :
    σ.value.transport (p.map (numbered q).continuous) (X ∘ q) ≪≫ atNumbering σ q e' X =
      atNumbering σ q e X ≪≫ valueTransport σ p X :=
  renumber_transport σ _ (p.map (numbered (numbering K)).continuous) _ (fun t => Emb.ext' fun i z =>
    congrArg (fun j => (p t).1 (j, z)) ((numbering K).apply_symm_apply (q i)).symm) _ _ _

/-- The comparison along a bijection of index sets. -/
def reindex (u : L ≃ K) {e : Emb K} {e' : Emb L} {X : K → A} {X' : L → A}
    (he : e' = Emb.select u u.injective e) (hX : X' = X ∘ u) :
    valueObj σ e' X' ≅ valueObj σ e X :=
  renumber σ ((numbering L).trans (u.trans (numbering K).symm))
    (Emb.ext' fun i z => by
      subst he
      exact congrArg (fun j => e.1 (j, z)) ((numbering K).apply_symm_apply _).symm)
    (funext fun i => by
      subst hX
      exact congrArg X ((numbering K).apply_symm_apply _).symm)

/-- Comparisons along equal bijections. -/
theorem reindex_congr {u u' : L ≃ K} (h : u = u') {e : Emb K} {e' : Emb L} {X : K → A}
    {X' : L → A} (he : e' = Emb.select u u.injective e) (hX : X' = X ∘ u) :
    reindex σ u he hX = reindex σ u' (h ▸ he) (h ▸ hX) := by
  subst h
  rfl

/-- The comparison along the identity. -/
theorem reindex_refl {e : Emb K} {X : K → A}
    (he : e = Emb.select (Equiv.refl K) (Equiv.refl K).injective e) (hX : X = X ∘ Equiv.refl K) :
    reindex σ (Equiv.refl K) he hX = Iso.refl _ :=
  (renumber_congr σ (Equiv.ext fun i => (numbering K).symm_apply_apply i) _ _).trans
    (renumber_refl σ _ _)

/-- Comparisons along bijections compose. -/
theorem reindex_trans (u' : N ≃ L) (u : L ≃ K) {e : Emb K} {e' : Emb L} {e'' : Emb N}
    {X : K → A} {X' : L → A} {X'' : N → A}
    (he' : e'' = Emb.select u' u'.injective e') (hX' : X'' = X' ∘ u')
    (he : e' = Emb.select u u.injective e) (hX : X' = X ∘ u) :
    reindex σ u' he' hX' ≪≫ reindex σ u he hX = reindex σ (u'.trans u)
      (he'.trans (by rw [he]; rfl)) (hX'.trans (by rw [hX]; rfl)) :=
  (renumber_trans σ _ _ _ _ _ _).trans (renumber_congr σ (Equiv.ext fun i => by simp) _ _)

/-- The comparison along a bijection at numberings. -/
theorem atNumbering_reindex (u : L ≃ K) (q : Fin r ≃ L) {e : Emb K} {e' : Emb L} {X : K → A}
    {X' : L → A} (he : e' = Emb.select u u.injective e) (hX : X' = X ∘ u) :
    atNumbering σ q e' X' ≪≫ reindex σ u he hX =
      σ.value.cast (e := numbered q e') (e' := numbered (q.trans u) e) (by subst he; rfl)
        (by subst hX; rfl) ≪≫ atNumbering σ (q.trans u) e X := by
  subst he hX
  exact ((renumber_trans σ _ _ _ _ _ _).trans
    (renumber_congr σ (Equiv.ext fun i => by simp) _ _)).trans (Iso.refl_trans _).symm

/-- The comparison along a bijection is natural in the labels. -/
theorem reindex_natural (u : L ≃ K) {e : Emb K} {e' : Emb L} {X Y : K → A}
    (he : e' = Emb.select u u.injective e) (f : X ⟶ Y) :
    ((value σ L).obj ⟨e'⟩).map (fun i => f (u i)) ≫ (reindex σ u he (rfl : Y ∘ u = _)).hom =
      (reindex σ u he (rfl : X ∘ u = _)).hom ≫ ((value σ K).obj ⟨e⟩).map f := by
  refine renumber_natural σ _ _ _ _ (fun i => f ((numbering K) i)) _ fun i => ?_
  have key : ∀ {j j' : K} (h : j = j'), f j ≫ eqToHom (congrArg Y h) =
      eqToHom (congrArg X h) ≫ f j' := fun h => by subst h; simp
  exact key ((numbering K).apply_symm_apply (u (numbering L i))).symm

/-- The comparison along a bijection commutes with transport. -/
theorem reindex_transport (u : L ≃ K) {e f : Emb K} {e' f' : Emb L} {X : K → A} {X' : L → A}
    (p : Path e f) (q : Path e' f') (h : ∀ t, q t = Emb.select u u.injective (p t))
    (he : e' = Emb.select u u.injective e) (hf : f' = Emb.select u u.injective f)
    (hX : X' = X ∘ u) :
    valueTransport σ q X' ≪≫ reindex σ u hf hX = reindex σ u he hX ≪≫ valueTransport σ p X :=
  renumber_transport σ _ (p.map (numbered (numbering K)).continuous)
    (q.map (numbered (numbering L)).continuous) (fun t => by
      show numbered (numbering L) (q t) = _
      rw [h t]
      exact Emb.ext' fun i z =>
        congrArg (fun j => (p t).1 (j, z)) ((numbering K).apply_symm_apply _).symm) _ _ _

variable {n m : ℕ}

/-- An operation at numberings of the smaller and of the larger discs. -/
def opAt (O : σ.Operation n m) (q' : Fin n ≃ L) (q : Fin m ≃ K) {e : Emb K} {e' : Emb L}
    {X : K → A} {X' : L → A} (he : numbered q' e' = O.config.precomp (numbered q e))
    (hX : O.label (X' ∘ q') = X ∘ q) : valueObj σ e' X' ≅ valueObj σ e X :=
  (atNumbering σ q' e' X').symm ≪≫ σ.value.cast he rfl ≪≫ O.app (numbered q e) (X' ∘ q') ≪≫
    σ.value.cast rfl hX ≪≫ atNumbering σ q e X

/-- An operation at numberings, followed by a comparison along a bijection. -/
theorem opAt_reindex (O : σ.Operation n m) (q' : Fin n ≃ L) (q : Fin m ≃ K) (u : K ≃ N)
    {e : Emb K} {e' : Emb L} {f : Emb N} {X : K → A} {X' : L → A} {Y : N → A}
    (he : numbered q' e' = O.config.precomp (numbered q e)) (hX : O.label (X' ∘ q') = X ∘ q)
    (hu : e = Emb.select u u.injective f) (hY : X = Y ∘ u) :
    opAt σ O q' q he hX ≪≫ reindex σ u hu hY = opAt σ O q' (q.trans u)
      (he.trans (by subst hu; rfl)) (hX.trans (by subst hY; rfl)) := by
  subst hu hY
  have h : atNumbering σ q _ _ ≪≫ reindex σ u rfl rfl = atNumbering σ (q.trans u) f Y :=
    (atNumbering_reindex σ u q rfl rfl).trans (Iso.refl_trans _)
  simp only [opAt, Iso.trans_assoc]
  exact congrArg (fun i => _ ≪≫ _ ≪≫ _ ≪≫ _ ≪≫ i) h

/-- A comparison along a bijection, followed by an operation at numberings. -/
theorem reindex_opAt (O : σ.Operation n m) (q'' : Fin n ≃ N) (u : N ≃ L) (q : Fin m ≃ K)
    {e : Emb K} {e' : Emb L} {e'' : Emb N} {X : K → A} {X' : L → A} {X'' : N → A}
    (hu : e'' = Emb.select u u.injective e') (hY : X'' = X' ∘ u)
    (he : numbered (q''.trans u) e' = O.config.precomp (numbered q e))
    (hX : O.label (X' ∘ q''.trans u) = X ∘ q) :
    reindex σ u hu hY ≪≫ opAt σ O (q''.trans u) q he hX =
      opAt σ O q'' q (show numbered q'' e'' = _ by subst hu; exact he)
        (show O.label (X'' ∘ q'') = _ by subst hY; exact hX) := by
  subst hu hY
  have h : atNumbering σ q'' _ _ ≪≫ reindex σ u rfl rfl = atNumbering σ (q''.trans u) e' X' :=
    (atNumbering_reindex σ u q'' rfl rfl).trans (Iso.refl_trans _)
  have key : ∀ {Z Z' W : E} (a : Z ≅ W) (r : W ≅ Z'), r ≪≫ (a ≪≫ r).symm = a.symm :=
    fun a r => Iso.ext (by simp)
  have h' : reindex σ u rfl rfl ≪≫ (atNumbering σ (q''.trans u) e' X').symm =
      (atNumbering σ q'' _ _).symm :=
    (congrArg (fun i => reindex σ u rfl rfl ≪≫ i.symm) h.symm).trans (key _ _)
  simp only [opAt, ← Iso.trans_assoc (reindex σ u rfl rfl)]
  exact congrArg (fun i => i ≪≫ _) h'

/-- Equal numberings give equal operations. -/
theorem opAt_congr (O : σ.Operation n m) {p' q' : Fin n ≃ L} {p q : Fin m ≃ K} (h' : q' = p')
    (h : q = p) {e : Emb K} {e' : Emb L} {X : K → A} {X' : L → A}
    (he : numbered q' e' = O.config.precomp (numbered q e)) (hX : O.label (X' ∘ q') = X ∘ q) :
    opAt σ O q' q he hX = opAt σ O p' p (h' ▸ h ▸ he) (h' ▸ h ▸ hX) := by
  subst h' h
  rfl

/-- An operation does not depend on numberings that differ by renumberings sliding over it. -/
theorem opAt_slide (O : σ.Operation n m) {α : Equiv.Perm (Fin n)} {β : Equiv.Perm (Fin m)}
    (h : O.Slides α β) (q' : Fin n ≃ L) (q : Fin m ≃ K) {e : Emb K} {e' : Emb L} {X : K → A}
    {X' : L → A} (he : numbered q' e' = O.config.precomp (numbered q e))
    (hX : O.label (X' ∘ q') = X ∘ q)
    (he₂ : numbered (α.trans q') e' = O.config.precomp (numbered (β.trans q) e))
    (hX₂ : O.label (X' ∘ α.trans q') = X ∘ β.trans q) :
    opAt σ O (α.trans q') (β.trans q) he₂ hX₂ = opAt σ O q' q he hX := by
  have ha := renumber_atNumbering σ α q' e' X'
  have hb := renumber_atNumbering σ β q e X
  have key : ∀ {Z Z₀ Z₁ Z₂ Z₃ W₀ W₁ W₂ W₃ W : E} (mL : W₀ ≅ Z₀) (a : Z₀ ≅ Z) (c₀ : Z₀ ≅ Z₁)
      (f : Z₁ ≅ Z₂) (c₁ : Z₂ ≅ Z₃) (b : Z₃ ≅ W) (d₀ : W₀ ≅ W₁) (f' : W₁ ≅ W₂) (d₁ : W₂ ≅ W₃)
      (mR : W₃ ≅ Z₃), d₀ ≪≫ f' ≪≫ d₁ ≪≫ mR = mL ≪≫ c₀ ≪≫ f ≪≫ c₁ →
      (mL ≪≫ a).symm ≪≫ d₀ ≪≫ f' ≪≫ d₁ ≪≫ mR ≪≫ b = a.symm ≪≫ c₀ ≪≫ f ≪≫ c₁ ≪≫ b := by
    intro Z Z₀ Z₁ Z₂ Z₃ W₀ W₁ W₂ W₃ W mL a c₀ f c₁ b d₀ f' d₁ mR hh
    have h₂ := congrArg (fun i => i ≪≫ b) hh
    simp only [Iso.trans_assoc] at h₂
    rw [h₂]
    exact Iso.ext (by simp)
  simp only [opAt]
  refine Eq.trans ?_ (key (renumber σ α (e' := numbered (α.trans q') e') (X' := X' ∘ α.trans q')
      rfl rfl) (atNumbering σ q' e' X') (σ.value.cast he rfl) (O.app (numbered q e) (X' ∘ q'))
    (σ.value.cast rfl hX) (atNumbering σ q e X) (σ.value.cast he₂ rfl)
    (O.app (numbered (β.trans q) e) (X' ∘ α.trans q')) (σ.value.cast rfl hX₂)
    (renumber σ β rfl rfl) ?_)
  · rw [ha, hb]
  exact slide_cast σ O h _ _ _ _ _ _ _ _

/-- A natural operation at numberings is natural in the labels. -/
theorem opAt_natural (O : NaturalOp σ n m) (q' : Fin n ≃ L) (q : Fin m ≃ K) {e : Emb K}
    {e' : Emb L} {X Y : K → A} {X' Y' : L → A}
    (he : numbered q' e' = O.config.precomp (numbered q e))
    (hX : O.label.obj (X' ∘ q') = X ∘ q) (hY : O.label.obj (Y' ∘ q') = Y ∘ q)
    (g : X' ⟶ Y') (f : X ⟶ Y)
    (h : O.label.map (fun i => g (q' i)) ≫ eqToHom hY = eqToHom hX ≫ fun i => f (q i)) :
    ((value σ L).obj ⟨e'⟩).map g ≫ (opAt σ O.op q' q he hY).hom =
      (opAt σ O.op q' q he hX).hom ≫ ((value σ K).obj ⟨e⟩).map f := by
  have a := atNumbering_natural σ q' e' g
  have b := atNumbering_natural σ q e f
  have c := O.natural (X := X' ∘ q') (Y := Y' ∘ q') (X' := X ∘ q) (Y' := Y ∘ q) he hX hY
    (fun i => g (q' i)) (fun i => f (q i)) h
  have key : ∀ {Z Z' W W' M M' N N' U U' V V' : E} (g₀ : Z ⟶ Z') (aX : W ≅ Z) (aY : W' ≅ Z')
      (gs : W ⟶ W') (c₀ : W ≅ M) (f₀ : M ≅ N) (c₁ : N ≅ U) (d₀ : W' ≅ M') (f₁ : M' ≅ N')
      (d₁ : N' ≅ U') (gp : U ⟶ U') (bX : U ≅ V) (bY : U' ≅ V') (g₁ : V ⟶ V'),
      gs ≫ aY.hom = aX.hom ≫ g₀ → gp ≫ bY.hom = bX.hom ≫ g₁ →
      gs ≫ (d₀ ≪≫ f₁ ≪≫ d₁).hom = (c₀ ≪≫ f₀ ≪≫ c₁).hom ≫ gp →
        g₀ ≫ (aY.symm ≪≫ d₀ ≪≫ f₁ ≪≫ d₁ ≪≫ bY).hom =
          (aX.symm ≪≫ c₀ ≪≫ f₀ ≪≫ c₁ ≪≫ bX).hom ≫ g₁ := by
    intro Z Z' W W' M M' N N' U U' V V' g₀ aX aY gs c₀ f₀ c₁ d₀ f₁ d₁ gp bX bY g₁ h₁ h₂ h₃
    simp only [Iso.trans_hom, Category.assoc] at h₃
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [show g₀ = aX.inv ≫ gs ≫ aY.hom by rw [h₁, Iso.inv_hom_id_assoc]]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h₃, h₂]
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c

/-- A natural operation at numberings commutes with transport. -/
theorem opAt_transport (O : NaturalOp σ n m) (q' : Fin n ≃ L) (q : Fin m ≃ K) {e f : Emb K}
    {e' f' : Emb L} (p : Path e f) (s : Path e' f')
    (hs : ∀ t, numbered q' (s t) = O.config.precomp (numbered q (p t)))
    {X : K → A} {X' : L → A} (he : numbered q' e' = O.config.precomp (numbered q e))
    (hf : numbered q' f' = O.config.precomp (numbered q f))
    (hX : O.label.obj (X' ∘ q') = X ∘ q) :
    valueTransport σ s X' ≪≫ opAt σ O.op q' q hf hX =
      opAt σ O.op q' q he hX ≪≫ valueTransport σ p X := by
  have a := atNumbering_transport σ q' s X'
  have b := atNumbering_transport σ q p X
  have c := O.transport (p.map (numbered q).continuous) (s.map (numbered q').continuous) hs he hf hX
  have key : ∀ {Z Z' W W' M M' N N' U U' V V' : E} (t : Z ≅ Z') (aX : W ≅ Z) (aY : W' ≅ Z')
      (ts : W ≅ W') (c₀ : W ≅ M) (f₀ : M ≅ N) (c₁ : N ≅ U) (d₀ : W' ≅ M') (f₁ : M' ≅ N')
      (d₁ : N' ≅ U') (tp : U ≅ U') (bX : U ≅ V) (bY : U' ≅ V') (t' : V ≅ V'),
      ts ≪≫ aY = aX ≪≫ t → tp ≪≫ bY = bX ≪≫ t' →
      ts ≪≫ d₀ ≪≫ f₁ ≪≫ d₁ = (c₀ ≪≫ f₀ ≪≫ c₁) ≪≫ tp →
        t ≪≫ aY.symm ≪≫ d₀ ≪≫ f₁ ≪≫ d₁ ≪≫ bY =
          (aX.symm ≪≫ c₀ ≪≫ f₀ ≪≫ c₁ ≪≫ bX) ≪≫ t' := by
    intro Z Z' W W' M M' N N' U U' V V' t aX aY ts c₀ f₀ c₁ d₀ f₁ d₁ tp bX bY t' h₁ h₂ h₃
    refine Iso.ext ?_
    replace h₁ := congrArg Iso.hom h₁
    replace h₂ := congrArg Iso.hom h₂
    replace h₃ := congrArg Iso.hom h₃
    simp only [Iso.trans_hom, Category.assoc] at h₁ h₂ h₃
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [show t.hom = aX.inv ≫ ts.hom ≫ aY.hom by rw [h₁, Iso.inv_hom_id_assoc]]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% h₃, h₂]
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c

end FiniteIndex

end FactorizationHomology.Bridge.HalfPlane

end
