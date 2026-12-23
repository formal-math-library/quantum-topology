/-
The span comparing endomorphisms along a pairing.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerReduction
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.FusionFieldTheory.Proofs.Powers.HomSpace
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackOfIso

/-!
# The span of a pairing

Let `(p₀, p₁) : P ⟶ H₀ × H₁` and `(d₂, d₀) : Y ⟶ G × E` be levelwise equivalences, `pf : P ⟶ G`
a third map and `d₁ : Y ⟶ F`.  The points of `P` over `a₀` with the witnesses of `Y` over their
images in `G` and over `e₀` form a diagram `W` with an equivalence `W ⟶ H₁` and a map `W ⟶ F`.
The latter is an equivalence as soon as, for families of any kind, every family of `F` is the
composite of exactly one family of `P` over `a₀` with `e₀`.

* `HigherFusion.PairingSpan.apex`, `toTarget`, `toComposite`: the diagram and its two maps.
* `HigherFusion.PairingSpan.isWeakEquivalence_toComposite`: the criterion.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory (powerPath powerPath_ev)

noncomputable section

namespace HigherFusion.PairingSpan

variable {m : ℕ}

/-- The map constant at the images of an object in all levels. -/
def constAt {A : NUpleSimplicialSpace.{0} m} (Z : NUpleSimplicialSpace.{0} m) (z : Z.Obj) :
    A ⟶ Z where
  app M := SSet.const ((Z.map (toZero M.unop).op).app (op ⦋0⦌) z)
  naturality M M' φ := by
    rw [SSet.comp_const, show toZero M'.unop = φ.unop ≫ toZero M.unop from hom_zeroIndex_ext _ _,
      op_comp, Z.map_comp]
    exact (SSet.const_comp ((Z.map (toZero M.unop).op).app (op ⦋0⦌) z) (Z.map φ)).symm

/-- The value of the constant map. -/
theorem objMap_constAt {A Z : NUpleSimplicialSpace.{0} m} (z : Z.Obj) (a : A.Obj) :
    objMap (constAt (A := A) Z z) a = z := by
  refine (const_app_vertex _ a).trans ?_
  rw [show toZero (zeroIndex m) = 𝟙 _ from hom_zeroIndex_ext _ _]
  exact congrArg (fun f => f.app (op ⦋0⦌) z) (Z.map_id _)

section Classes

variable {A B Z : SSet.{0}} {L : SSet.{0}}

/-- The class of the constant family at a point. -/
def constClass (L : SSet.{0}) (z : Z _⦋0⦌) : SSet.π₀ ((ihom L).obj Z) :=
  SSet.mapπ₀ (Canon.constantFamilyMaps L Z) (SSet.π₀.mk z)

/-- A constant map carries every family to the constant one. -/
theorem mapπ₀_ihom_const (z : Z _⦋0⦌) (c : SSet.π₀ ((ihom L).obj A)) :
    SSet.mapπ₀ ((ihom L).map (SSet.const z : A ⟶ Z)) c = constClass L z := by
  have e : (ihom L).map (SSet.const z : A ⟶ Z) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ (SSet.const z : Δ[0] ⟶ Z) ≫
        Canon.constantFamilyMaps L Z := by
    rw [CobordismLow.DimensionOne.constantFamilyMaps_naturality,
      show (SSet.const z : A ⟶ Z) = SSet.stdSimplex.isTerminalObj₀.from A ≫ SSet.const z from
        (SSet.comp_const _ _).symm, Functor.map_comp, ← Category.assoc]
    exact congrArg (· ≫ _) (FusionFieldTheory.ihom_obj₀_hom_ext L _ _)
  rw [e, SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply, constClass]
  refine congrArg _ ?_
  induction SSet.mapπ₀ (SSet.stdSimplex.isTerminalObj₀.from ((ihom L).obj A)) c with
  | _ p => rw [SSet.mapπ₀_mk, const_app_vertex]

/-- The two ends of families of paths are in the same classes. -/
theorem mapπ₀_ihom_ev [SSet.KanComplex Z] (c : SSet.π₀ ((ihom L).obj (pathSpace Z))) :
    SSet.mapπ₀ ((ihom L).map (pathSpace.ev Z 0)) c =
      SSet.mapπ₀ ((ihom L).map (pathSpace.ev Z 1)) c := by
  have : SSet.KanComplex ((ihom L).obj Z) := inferInstance
  rw [← powerPath_ev (K := L) Z 0, ← powerPath_ev (K := L) Z 1, SSet.mapπ₀_comp_apply,
    SSet.mapπ₀_comp_apply]
  obtain ⟨d, hd⟩ := (isWeakEquivalence_pathSpace_ev ((ihom L).obj Z) 0).bijective_mapπ₀.2
    (SSet.mapπ₀ (pathSpace.ev ((ihom L).obj Z) 0) (SSet.mapπ₀ (powerPath L Z) c))
  have key : ∀ i e, SSet.mapπ₀ (pathSpace.ev ((ihom L).obj Z) i)
      (SSet.mapπ₀ (pathSpace.const ((ihom L).obj Z)) e) = e := fun i e => by
    rw [← SSet.mapπ₀_comp_apply, pathSpace.const_ev, SSet.mapπ₀_id_apply]
  have hc : SSet.mapπ₀ (powerPath L Z) c = SSet.mapπ₀ (pathSpace.const ((ihom L).obj Z))
      (SSet.mapπ₀ (pathSpace.ev ((ihom L).obj Z) 0) (SSet.mapπ₀ (powerPath L Z) c)) :=
    (isWeakEquivalence_pathSpace_ev ((ihom L).obj Z) 0).bijective_mapπ₀.1 (key 0 _).symm
  rw [hc, key, key]

/-- A family of points of a homotopy fibre product has two families of images in one class. -/
theorem mapπ₀_ihom_condition {f : A ⟶ Z} {g : B ⟶ Z} [SSet.KanComplex Z]
    (c : SSet.π₀ ((ihom L).obj (hoPullback f g))) :
    SSet.mapπ₀ ((ihom L).map f) (SSet.mapπ₀ ((ihom L).map (hoPullback.fst f g)) c) =
      SSet.mapπ₀ ((ihom L).map g) (SSet.mapπ₀ ((ihom L).map (hoPullback.snd f g)) c) := by
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    hoPullback.condition₀, hoPullback.condition₁, Functor.map_comp, Functor.map_comp,
    SSet.mapπ₀_comp_apply, SSet.mapπ₀_comp_apply]
  exact mapπ₀_ihom_ev _

/-- Classes of families of pairs with equal components are equal. -/
theorem π₀_ihom_tensor_ext [SSet.KanComplex A] [SSet.KanComplex B]
    {c d : SSet.π₀ ((ihom L).obj (A ⊗ B))}
    (h₁ : SSet.mapπ₀ ((ihom L).map (fst A B)) c = SSet.mapπ₀ ((ihom L).map (fst A B)) d)
    (h₂ : SSet.mapπ₀ ((ihom L).map (snd A B)) c = SSet.mapπ₀ ((ihom L).map (snd A B)) d) :
    c = d := by
  let e := prodComparison (ihom L) A B
  apply (isWeakEquivalence_of_isIso e).bijective_mapπ₀.1
  obtain ⟨u, rfl⟩ := c.mk_surjective
  obtain ⟨v, rfl⟩ := d.mk_surjective
  simp only [SSet.mapπ₀_mk] at h₁ h₂ ⊢
  have : SSet.KanComplex ((ihom L).obj A) := inferInstance
  have : SSet.KanComplex ((ihom L).obj B) := inferInstance
  obtain ⟨a⟩ := nonempty_edge_of_π₀_mk_eq _ h₁
  obtain ⟨b⟩ := nonempty_edge_of_π₀_mk_eq _ h₂
  exact SSet.π₀.sound (SSet.Edge.mk (a.edge, b.edge) (Prod.ext a.src_eq b.src_eq)
    (Prod.ext a.tgt_eq b.tgt_eq))

end Classes

section Leg

variable {X Y Z : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]

/-- The second projection of a homotopy fibre product along an equivalence is one. -/
theorem isWeakEquivalence_snd_of_fst {f : X ⟶ Z} (hf : IsWeakEquivalence f) (g : Y ⟶ Z) :
    IsWeakEquivalence (hoPullback.snd f g) := by
  have h := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := f) (g := g)
    (f' := 𝟙 Z) (g' := g) hf (isWeakEquivalence_id Y) (isWeakEquivalence_id Z) (by simp) (by simp)
  have h' := h.comp (isWeakEquivalence_hoPullback_snd_of_isIso (𝟙 Z) g)
  rwa [hoPullback.map_snd, Category.comp_id] at h'

end Leg

section Level

variable {P H₀ H₁ G Y E F : SSet.{0}} [SSet.KanComplex P] [SSet.KanComplex H₀]
  [SSet.KanComplex H₁] [SSet.KanComplex G] [SSet.KanComplex Y] [SSet.KanComplex E]
  (p₀ : P ⟶ H₀) (p₁ : P ⟶ H₁) (pf : P ⟶ G) (d₂ : Y ⟶ G) (d₀ : Y ⟶ E) (d₁ : Y ⟶ F)
  (a₀ : H₀ _⦋0⦌) (e₀ : E _⦋0⦌)

/-- The second projection, on families. -/
theorem mapπ₀_ihom_lift_snd {A B D : SSet.{0}} {L : SSet.{0}} (f : A ⟶ B) (g : A ⟶ D)
    (z : SSet.π₀ ((ihom L).obj A)) :
    SSet.mapπ₀ ((ihom L).map (snd B D)) (SSet.mapπ₀ ((ihom L).map (lift f g)) z) =
      SSet.mapπ₀ ((ihom L).map g) z := by
  rw [← SSet.mapπ₀_comp_apply, ← Functor.map_comp, lift_snd]

/-- The first projection, on families. -/
theorem mapπ₀_ihom_lift_fst {A B D : SSet.{0}} {L : SSet.{0}} (f : A ⟶ B) (g : A ⟶ D)
    (z : SSet.π₀ ((ihom L).obj A)) :
    SSet.mapπ₀ ((ihom L).map (fst B D)) (SSet.mapπ₀ ((ihom L).map (lift f g)) z) =
      SSet.mapπ₀ ((ihom L).map f) z := by
  rw [← SSet.mapπ₀_comp_apply, ← Functor.map_comp, lift_fst]

/-- The criterion at one level. -/
theorem isWeakEquivalence_levelComposite (hP : IsWeakEquivalence (lift p₀ p₁))
    (hY : IsWeakEquivalence (lift d₂ d₀))
    (h : ∀ (L : SSet.{0}) (c : SSet.π₀ ((ihom L).obj F)),
      ∃! Φ : SSet.π₀ ((ihom L).obj P),
        SSet.mapπ₀ ((ihom L).map p₀) Φ = constClass L a₀ ∧
          ∃ y : SSet.π₀ ((ihom L).obj Y),
            SSet.mapπ₀ ((ihom L).map d₂) y = SSet.mapπ₀ ((ihom L).map pf) Φ ∧
            SSet.mapπ₀ ((ihom L).map d₀) y = constClass L e₀ ∧
            SSet.mapπ₀ ((ihom L).map d₁) y = c) :
    IsWeakEquivalence (hoPullback.fst (lift d₂ d₀)
      (lift (hoPullback.fst (lift p₀ p₁) (lift (SSet.const a₀) (𝟙 H₁)) ≫ pf) (SSet.const e₀)) ≫
        d₁) := by
  have : SSet.KanComplex (H₀ ⊗ H₁) := kanComplex_tensor H₀ H₁
  have : SSet.KanComplex (G ⊗ E) := kanComplex_tensor G E
  let f := lift p₀ p₁
  let g := lift (SSet.const a₀ : H₁ ⟶ H₀) (𝟙 H₁)
  let f' := lift d₂ d₀
  let g' := lift (hoPullback.fst f g ≫ pf) (SSet.const e₀)
  have : SSet.KanComplex (hoPullback f g) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback f' g') := kanComplex_hoPullback _ _
  refine (Bridge.isWeakEquivalence_iff _).1
    (CobordismLow.DimensionOne.isWeakEquivalence_of_bijective_ihom _ fun L => ?_)
  have hb : ∀ {A B : SSet.{0}} [SSet.KanComplex A] [SSet.KanComplex B] {r : A ⟶ B},
      IsWeakEquivalence r → Function.Bijective (SSet.mapπ₀ ((ihom L).map r)) := fun hr =>
    ((Bridge.isWeakEquivalence_iff _).1 (CobordismLow.Local.isWeakEquivalence_ihom_map L
      ((Bridge.isWeakEquivalence_iff _).2 hr))).bijective_mapπ₀
  let T : ∀ {A B : SSet.{0}}, (A ⟶ B) → SSet.π₀ ((ihom L).obj A) → SSet.π₀ ((ihom L).obj B) :=
    fun r => SSet.mapπ₀ ((ihom L).map r)
  have cm : ∀ {A B D : SSet.{0}} (r : A ⟶ B) (r' : B ⟶ D) (z : SSet.π₀ ((ihom L).obj A)),
      T (r ≫ r') z = T r' (T r z) := fun r r' z => by
    simp only [T, Functor.map_comp, SSet.mapπ₀_comp_apply]
  have extP : ∀ {u v}, T p₀ u = T p₀ v → T p₁ u = T p₁ v → u = v := fun {u v} e₁ e₂ =>
    (hb hP).1 (π₀_ihom_tensor_ext
      ((mapπ₀_ihom_lift_fst _ _ u).trans (e₁.trans (mapπ₀_ihom_lift_fst _ _ v).symm))
      ((mapπ₀_ihom_lift_snd _ _ u).trans (e₂.trans (mapπ₀_ihom_lift_snd _ _ v).symm)))
  have extY : ∀ {u v}, T d₂ u = T d₂ v → T d₀ u = T d₀ v → u = v := fun {u v} e₁ e₂ =>
    (hb hY).1 (π₀_ihom_tensor_ext
      ((mapπ₀_ihom_lift_fst _ _ u).trans (e₁.trans (mapπ₀_ihom_lift_fst _ _ v).symm))
      ((mapπ₀_ihom_lift_snd _ _ u).trans (e₂.trans (mapπ₀_ihom_lift_snd _ _ v).symm)))
  let Q := fun z => T (hoPullback.snd f g) (T (hoPullback.snd f' g') z)
  let Φ := fun z => T (hoPullback.fst f g) (T (hoPullback.snd f' g') z)
  let y := fun z => T (hoPullback.fst f' g') z
  have facts : ∀ z, T p₀ (Φ z) = constClass L a₀ ∧ T p₁ (Φ z) = Q z ∧
      T d₂ (y z) = T pf (Φ z) ∧ T d₀ (y z) = constClass L e₀ := by
    intro z
    have h₁ : T f (Φ z) = T g (Q z) := mapπ₀_ihom_condition _
    have h₂ : T f' (y z) = T g' (T (hoPullback.snd f' g') z) := mapπ₀_ihom_condition _
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine (mapπ₀_ihom_lift_fst p₀ p₁ _).symm.trans ((congrArg (T (fst _ _)) h₁).trans ?_)
      exact (mapπ₀_ihom_lift_fst _ _ _).trans (mapπ₀_ihom_const _ _)
    · refine (mapπ₀_ihom_lift_snd p₀ p₁ _).symm.trans ((congrArg (T (snd _ _)) h₁).trans ?_)
      exact (mapπ₀_ihom_lift_snd _ _ _).trans
        ((congrArg (fun r => SSet.mapπ₀ r _) ((ihom L).map_id _)).trans (SSet.mapπ₀_id_apply _))
    · refine (mapπ₀_ihom_lift_fst d₂ d₀ _).symm.trans ((congrArg (T (fst _ _)) h₂).trans ?_)
      exact (mapπ₀_ihom_lift_fst _ _ _).trans (cm _ _ _)
    · refine (mapπ₀_ihom_lift_snd d₂ d₀ _).symm.trans ((congrArg (T (snd _ _)) h₂).trans ?_)
      exact (mapπ₀_ihom_lift_snd _ _ _).trans (mapπ₀_ihom_const _ _)
  have hQ : Function.Bijective Q :=
    (hb (isWeakEquivalence_snd_of_fst hP g)).comp (hb (isWeakEquivalence_snd_of_fst hY g'))
  refine ⟨fun u v huv => ?_, fun c => ?_⟩
  · obtain ⟨a, b, c, d⟩ := facts u
    obtain ⟨a', b', c', d'⟩ := facts v
    obtain ⟨Ψ, -, hu⟩ := h L (T d₁ (y u))
    have e : Φ u = Φ v := (hu _ ⟨a, y u, c, d, rfl⟩).trans (hu _ ⟨a', y v, c', d',
      (cm _ _ v).symm.trans (huv.symm.trans (cm _ _ u))⟩).symm
    exact hQ.1 (b.symm.trans ((congrArg (T p₁) e).trans b'))
  · obtain ⟨Ψ, ⟨hΨ, y₁, e₂, e₀', e₁⟩, -⟩ := h L c
    obtain ⟨z, hz⟩ := hQ.2 (T p₁ Ψ)
    obtain ⟨a, b, c', d⟩ := facts z
    have hΦ : Φ z = Ψ := extP (a.trans hΨ.symm) (b.trans hz)
    have hy : y z = y₁ := extY (c'.trans ((congrArg (T pf) hΦ).trans e₂.symm)) (d.trans e₀'.symm)
    exact ⟨z, (cm _ _ z).trans ((congrArg (T d₁) hy).trans e₁)⟩

end Level

section Span

variable {P H₀ H₁ G Y E F : NUpleSimplicialSpace.{0} m} (p₀ : P ⟶ H₀) (p₁ : P ⟶ H₁) (pf : P ⟶ G)
  (d₂ : Y ⟶ G) (d₀ : Y ⟶ E) (d₁ : Y ⟶ F) (a₀ : H₀.Obj) (e₀ : E.Obj)

/-- The points of `P` over `a₀`. -/
abbrev fibre : NUpleSimplicialSpace.{0} m :=
  hoPullbackFunctor (lift p₀ p₁) (lift (constAt (A := H₁) H₀ a₀) (𝟙 H₁))

/-- The data that a point of the fibre asks of a witness. -/
abbrev fibreEnds : fibre p₀ p₁ a₀ ⟶ G ⊗ E :=
  lift (hoPullbackFunctor.fst _ _ ≫ pf) (constAt E e₀)

/-- The points of the fibre with witnesses of their composites with `e₀`. -/
abbrev apex : NUpleSimplicialSpace.{0} m :=
  hoPullbackFunctor (lift d₂ d₀) (fibreEnds p₀ p₁ pf a₀ e₀)

/-- The point of `P`. -/
abbrev toPoint : apex p₀ p₁ pf d₂ d₀ a₀ e₀ ⟶ P :=
  hoPullbackFunctor.snd _ _ ≫ hoPullbackFunctor.fst _ _

/-- The witness. -/
abbrev toWitness : apex p₀ p₁ pf d₂ d₀ a₀ e₀ ⟶ Y :=
  hoPullbackFunctor.fst _ _

/-- The map to `H₁`. -/
abbrev toTarget : apex p₀ p₁ pf d₂ d₀ a₀ e₀ ⟶ H₁ :=
  hoPullbackFunctor.snd _ _ ≫ hoPullbackFunctor.snd _ _

/-- The composite. -/
abbrev toComposite : apex p₀ p₁ pf d₂ d₀ a₀ e₀ ⟶ F :=
  toWitness p₀ p₁ pf d₂ d₀ a₀ e₀ ≫ d₁

variable {p₀ p₁ pf d₂ d₀ d₁ a₀ e₀}
  (kP : ∀ M, SSet.KanComplex (P.obj M)) (k₀ : ∀ M, SSet.KanComplex (H₀.obj M))
  (k₁ : ∀ M, SSet.KanComplex (H₁.obj M)) (kG : ∀ M, SSet.KanComplex (G.obj M))
  (kY : ∀ M, SSet.KanComplex (Y.obj M)) (kE : ∀ M, SSet.KanComplex (E.obj M))

include kP k₀ k₁ in
/-- The levels of the fibre are Kan complexes. -/
theorem kanComplex_fibre (M) : SSet.KanComplex ((fibre p₀ p₁ a₀).obj M) :=
  have := kP M
  have := k₁ M
  have := k₀ M
  have : SSet.KanComplex ((H₀ ⊗ H₁).obj M) := kanComplex_tensor (H₀.obj M) (H₁.obj M)
  kanComplex_hoPullback _ _

include kP k₀ k₁ kG kY kE in
/-- The levels of the apex are Kan complexes. -/
theorem kanComplex_apex (M) : SSet.KanComplex ((apex p₀ p₁ pf d₂ d₀ a₀ e₀).obj M) :=
  have := kanComplex_fibre (p₀ := p₀) (p₁ := p₁) (a₀ := a₀) kP k₀ k₁ M
  have := kY M
  have := kG M
  have := kE M
  have : SSet.KanComplex ((G ⊗ E).obj M) := kanComplex_tensor (G.obj M) (E.obj M)
  kanComplex_hoPullback _ _

include kP k₀ k₁ kG kY kE in
/-- The map to `H₁` is an equivalence when the two pairs are. -/
theorem isWeakEquivalence_toTarget
    (hP : ∀ M, IsWeakEquivalence ((lift p₀ p₁).app M))
    (hY : ∀ M, IsWeakEquivalence ((lift d₂ d₀).app M)) (M) :
    IsWeakEquivalence ((toTarget p₀ p₁ pf d₂ d₀ a₀ e₀).app M) := by
  have := kP M
  have := k₀ M
  have := k₁ M
  have := kG M
  have := kY M
  have := kE M
  have : SSet.KanComplex ((H₀ ⊗ H₁).obj M) := kanComplex_tensor (H₀.obj M) (H₁.obj M)
  have : SSet.KanComplex ((G ⊗ E).obj M) := kanComplex_tensor (G.obj M) (E.obj M)
  have := kanComplex_fibre (p₀ := p₀) (p₁ := p₁) (a₀ := a₀) kP k₀ k₁ M
  exact (isWeakEquivalence_snd_of_fst (hY M) _).comp (isWeakEquivalence_snd_of_fst (hP M) _)

include kP k₀ k₁ kG kY kE in
/-- **The composite is an equivalence.** It is one as soon as every family of `F` is the composite
with `e₀` of exactly one family of `P` over `a₀`. -/
theorem isWeakEquivalence_toComposite
    (hP : ∀ M, IsWeakEquivalence ((lift p₀ p₁).app M))
    (hY : ∀ M, IsWeakEquivalence ((lift d₂ d₀).app M)) (M)
    (h : ∀ (L : SSet.{0}) (c : SSet.π₀ ((ihom L).obj (F.obj M))),
      ∃! Φ : SSet.π₀ ((ihom L).obj (P.obj M)),
        SSet.mapπ₀ ((ihom L).map (p₀.app M)) Φ =
            constClass L ((H₀.map (toZero M.unop).op).app (op ⦋0⦌) a₀) ∧
          ∃ y : SSet.π₀ ((ihom L).obj (Y.obj M)),
            SSet.mapπ₀ ((ihom L).map (d₂.app M)) y = SSet.mapπ₀ ((ihom L).map (pf.app M)) Φ ∧
            SSet.mapπ₀ ((ihom L).map (d₀.app M)) y =
              constClass L ((E.map (toZero M.unop).op).app (op ⦋0⦌) e₀) ∧
            SSet.mapπ₀ ((ihom L).map (d₁.app M)) y = c) :
    IsWeakEquivalence ((toComposite p₀ p₁ pf d₂ d₀ d₁ a₀ e₀).app M) :=
  have := kP M
  have := k₀ M
  have := k₁ M
  have := kG M
  have := kY M
  have := kE M
  have e : (toComposite p₀ p₁ pf d₂ d₀ d₁ a₀ e₀).app M =
      hoPullback.fst (lift (d₂.app M) (d₀.app M))
        (lift (hoPullback.fst (lift (p₀.app M) (p₁.app M))
          (lift (SSet.const ((H₀.map (toZero M.unop).op).app (op ⦋0⦌) a₀)) (𝟙 (H₁.obj M))) ≫
            pf.app M) (SSet.const ((E.map (toZero M.unop).op).app (op ⦋0⦌) e₀))) ≫ d₁.app M :=
    rfl
  e ▸ isWeakEquivalence_levelComposite (p₀.app M) (p₁.app M) (pf.app M) (d₂.app M) (d₀.app M)
    (d₁.app M) _ _ (hP M) (hY M) h

end Span

end HigherFusion.PairingSpan
