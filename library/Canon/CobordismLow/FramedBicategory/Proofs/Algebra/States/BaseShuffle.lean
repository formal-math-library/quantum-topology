import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.Bend
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Gauge.UnitInvolution
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CancelNatural
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.CircleSentences
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.CoevPath
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.SwallowtailRobust

/-!
# Robust automorphisms shuffle plain circles

A path that exchanges the letters of some pairs and removes pairs one by one at the head, followed
by plain circles, is bent at the letters of each removed pair to a path that inserts a pair behind
the circles. Reduced to a normal form, that path shows that a robust automorphism of the first path
is a shuffle of its circles.

## Main definitions

* `CobordismLow.circlesPath`, `CobordismLow.circlesIso`: the path of some plain circles.
* `CobordismLow.evsPath`: pairs removed one by one at the head.
* `CobordismLow.bendPairIso`: a removal bent at both letters is an insertion behind what follows.

## Main results

* `CobordismLow.exists_evsAuto`: pairs removed at the head before circles.
* `CobordismLow.exists_shuffle_exchangePath`: exchanges before such a path.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory SymmetricMonoidalComputad

universe w v u o g

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M}

section Paths

variable {G : List O → List O → Type g}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')} {L L' L'' L₃ : List O}

/-- A cell between paths carried behind a path. -/
@[reducible]
def behindIso (p : Layers G L L') {q q' : Layers G L' L''}
    (n : q.eval obj hom ≅ q'.eval obj hom) :
    (p.append q).eval obj hom ≅ (p.append q').eval obj hom :=
  p.evalAppend obj hom q ≪≫ whiskerLeftIso _ n ≪≫ (p.evalAppend obj hom q').symm

/-- A cell between paths carried in front of a path. -/
@[reducible]
def frontIso {p p' : Layers G L L'} (κ : p.eval obj hom ≅ p'.eval obj hom)
    (r : Layers G L' L'') : (p.append r).eval obj hom ≅ (p'.append r).eval obj hom :=
  p.evalAppend obj hom r ≪≫ whiskerRightIso κ _ ≪≫ (p'.evalAppend obj hom r).symm

/-- Behind the empty path a cell is unchanged. -/
theorem behindIso_nil {q q' : Layers G L' L''} (n : q.eval obj hom ≅ q'.eval obj hom) :
    behindIso (.nil L') n = n := by
  ext
  simp [behindIso, Layers.evalAppend]

/-- Behind a layer and a path. -/
theorem behindIso_cons (f : Layer G L L') (p : Layers G L' L'') {q q' : Layers G L'' L₃}
    (n : q.eval obj hom ≅ q'.eval obj hom) :
    behindIso (.cons f p) n = whiskerLeftIso (f.eval obj hom) (behindIso p n) := by
  ext
  simp [behindIso, Layers.evalAppend]

/-- In front of a path behind a layer. -/
theorem frontIso_cons (f : Layer G L L') {p p' : Layers G L' L''}
    (κ : p.eval obj hom ≅ p'.eval obj hom) (r : Layers G L'' L₃) :
    frontIso (p := .cons f p) (p' := .cons f p') (whiskerLeftIso (f.eval obj hom) κ) r =
      whiskerLeftIso (f.eval obj hom) (frontIso κ r) := by
  ext
  simp [frontIso, Layers.evalAppend]

/-- A cell behind commutes with a cell in front. -/
theorem behindIso_comm {p p' : Layers G L L'} (κ : p.eval obj hom ≅ p'.eval obj hom)
    {r r' : Layers G L' L''} (n : r.eval obj hom ≅ r'.eval obj hom) :
    behindIso p n ≪≫ frontIso κ r' = frontIso κ r ≪≫ behindIso p' n := by
  ext
  simp [behindIso, frontIso, whisker_exchange_assoc]

/-- The two bracketings of three paths. -/
def appendAssocIso : ∀ {L L' L'' L₃ : List O} (p : Layers G L L') (q : Layers G L' L'')
    (r : Layers G L'' L₃),
    ((p.append q).append r).eval obj hom ≅ (p.append (q.append r)).eval obj hom
  | _, _, _, _, .nil _, _, _ => Iso.refl _
  | _, _, _, _, .cons _ p, q, r => whiskerLeftIso _ (appendAssocIso p q r)

/-- The two bracketings carry a cell in the middle to one another. -/
theorem appendAssocIso_natural : ∀ {L L' L'' L₃ : List O} (p : Layers G L L')
    {q q' : Layers G L' L''} (n : q.eval obj hom ≅ q'.eval obj hom) (r : Layers G L'' L₃),
    frontIso (behindIso p n) r ≪≫ appendAssocIso p q' r =
      appendAssocIso p q r ≪≫ behindIso p (frontIso n r)
  | _, _, _, _, .nil L, q, q', n, r => by
    ext
    simp [appendAssocIso, behindIso, frontIso, Layers.evalAppend]
  | _, _, _, _, .cons f p, q, q', n, r => by
    have h := congrArg (fun i => (whiskerLeftIso (f.eval obj hom) i).hom)
      (appendAssocIso_natural p n r)
    rw [behindIso_cons, behindIso_cons]
    refine Iso.ext ?_
    erw [frontIso_cons]
    simpa [appendAssocIso] using h

end Paths

variable {a b : O} (e : tensorObj (obj a) (obj b) ⟶ unit)
  (c : unit ⟶ tensorObj (obj a) (obj b))

/-- Some plain circles. -/
@[reducible]
def circlesPath (a b : O) : ℕ → Layers (ElbowLayer a b) ([] : List O) []
  | 0 => .nil []
  | k + 1 => (circlesPath a b k).append (circleLayers a b [])

variable (obj) in
/-- The path of some circles names their power. -/
def circlesIso : ∀ k : ℕ,
    (circlesPath a b k).eval obj (ElbowLayer.eval obj e c) ≅ endoPow (c ≫ e) k
  | 0 => Iso.refl _
  | k + 1 => (circlesPath a b k).evalAppend obj (ElbowLayer.eval obj e c) (circleLayers a b []) ≪≫
      whiskerRightIso (circlesIso k) _ ≪≫ whiskerLeftIso _ (circleCell obj e c)

/-- Pairs removed one by one at the head. -/
@[reducible]
def evsPath (a b : O) : ∀ P : List Unit, Layers (ElbowLayer a b) (pairList a b P) []
  | [] => .nil []
  | _ :: P => .cons (.of (.ev (pairList a b P))) (evsPath a b P)

/-- Some circles and pairs inserted behind them. -/
@[reducible]
def coevsPath (a b : O) (k : ℕ) :
    ∀ Q : List Unit, Layers (ElbowLayer a b) [] (pairList a b Q)
  | [] => circlesPath a b k
  | _ :: Q => (coevsPath a b k Q).append (.single (.of (.coev (pairList a b Q))))

variable (obj) in
/-- A shuffle of the circles with the pairs inserted behind them. -/
@[reducible]
def coevsAuto {k : ℕ} (σ : endoPow (c ≫ e) k ≅ endoPow (c ≫ e) k) : ∀ Q : List Unit,
    (coevsPath a b k Q).eval obj (ElbowLayer.eval obj e c) ≅
      (coevsPath a b k Q).eval obj (ElbowLayer.eval obj e c)
  | [] => circlesIso obj e c k ≪≫ σ ≪≫ (circlesIso obj e c k).symm
  | _ :: Q => frontIso (coevsAuto σ Q) (.single (.of (.coev (pairList a b Q))))

variable {e c} {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}

/-- Plain circles reduce to their number. -/
theorem exists_reduces_circlesPath : ∀ k : ℕ,
    ∃ (w : SwapWord ([] : List O) []) (m : SwapMove w (.id []))
      (θ : (⟨0, [], .id []⟩ : PairNormal a b []).eval obj e c ≫
          (circlesPath a b k).eval obj (ElbowLayer.eval obj e c) ≅
        (⟨k, [], w⟩ : PairNormal a b []).eval obj e c),
      PairNormal.Reduces φ ⟨0, [], .id []⟩ (circlesPath a b k) ⟨k, [], w⟩ θ ∧
      θ.hom ≫ (PairNormal.closedIso obj e c k m).hom =
        (PairNormal.closedIso obj e c 0 (.refl (.id []))).hom ▷ _ ≫ (λ_ _).hom ≫
          (circlesIso obj e c k).hom
  | 0 => by
    refine ⟨.id [], .refl _, _, .nil _, ?_⟩
    simp only [circlesIso, PairNormal.closedIso, SwapMove.eval, Iso.trans_hom, whiskerLeftIso_hom,
      Iso.refl_hom]
    dsimp only [endoPow, Layers.eval, SwapWord.eval, pairsHom, nest]
    bicategory
  | k + 1 => by
    obtain ⟨w, m, θ, hθ, e₁⟩ := exists_reduces_circlesPath k
    obtain ⟨w', m', η, hη, e₂⟩ := PairNormal.exists_reduces_circle (φ := φ) k m
    refine ⟨w', m', _, hθ.append hη, ?_⟩
    have h := reduces_step ((circlesPath a b k).evalAppend obj (ElbowLayer.eval obj e c)
      (circleLayers a b [])) θ (Iso.refl _) η (PairNormal.closedIso obj e c 0 (.refl (.id [])))
      (PairNormal.closedIso obj e c k m) (PairNormal.closedIso obj e c (k + 1) m')
      (circleCell obj e c) (Iso.refl _) (Iso.refl _)
      (circlesIso obj e c k)
      (e₁.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _).symm)))
      e₂
    refine Eq.trans ?_ (h.trans ?_)
    · congr 1
      simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.refl_hom, Bicategory.whiskerLeft_id,
        Category.id_comp]
    · congr 2
      simp only [circlesIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
        whiskerLeftIso_inv, Iso.refl_inv, Iso.refl_trans, id_whiskerRight,
        Bicategory.whiskerLeft_id, Category.comp_id, whiskerLeftIso_hom, whiskerRightIso_hom]
      rfl

/-- A cell on the circles, conjugated through their reduction. -/
theorem conj_circles {B : Type u} [Bicategory.{w, v} B] {x : B} {N₀ p E R : x ⟶ x}
    (θ : N₀ ≫ p ≅ E ≫ R) (F₀ : N₀ ≅ 𝟙 x) (F : E ≫ R ≅ E) (C : p ≅ E) (σ : E ≅ E)
    (e : θ.hom ≫ F.hom = F₀.hom ▷ p ≫ (λ_ p).hom ≫ C.hom)
    (hF : σ.hom ▷ R ≫ F.hom = F.hom ≫ σ.hom) :
    θ.symm ≪≫ whiskerLeftIso N₀ (C ≪≫ σ ≪≫ C.symm) ≪≫ θ = whiskerRightIso σ R := by
  ext
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.inv_comp_eq, ← cancel_mono F.hom]
  simp only [Category.assoc, whiskerLeftIso_hom, whiskerRightIso_hom, hF, reassoc_of% e, e]
  rw [whisker_exchange_assoc, leftUnitor_naturality_assoc]
  simp

/-- The conjugate of a cell on a first factor through a step behind it. -/
theorem conj_step_behind {B : Type u} [Bicategory.{w, v} B] {x y z : B} {E : x ⟶ x}
    {A : x ⟶ y} {A' : x ⟶ z} {q : y ⟶ z} (ι : A ≫ q ≅ A') (σ : E ≅ E) :
    (α_ E A q ≪≫ whiskerLeftIso E ι).symm ≪≫ whiskerRightIso (whiskerRightIso σ A) q ≪≫
        (α_ E A q ≪≫ whiskerLeftIso E ι) = whiskerRightIso σ A' := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [associator_naturality_left_assoc, ← whisker_exchange]
  simp

/-- A pair inserted behind a normal form reduces by a step behind its circles. -/
theorem exists_reduces_coev {L : List O} (n : ℕ) (P : List Unit)
    (w : SwapWord (pairList a b P) L) :
    ∃ (w' : SwapWord (pairList a b (() :: P)) (a :: b :: L))
      (ι : (pairsHom obj c P ≫ w.eval obj) ≫
          (Layers.single (.of (.coev L) : Layer (ElbowLayer a b) L _)).eval obj
            (ElbowLayer.eval obj e c) ≅ pairsHom obj c (() :: P) ≫ w'.eval obj),
      PairNormal.Reduces φ ⟨n, P, w⟩ (.single (.of (.coev L))) ⟨n, () :: P, w'⟩
        (α_ (endoPow (c ≫ e) n) _ _ ≪≫ whiskerLeftIso _ ι) := by
  let A : SwapWord (pairList a b (() :: P)) (a :: b :: L) :=
    .comp (.lift a (.lift b (.comp w (.id L)))) (.id _)
  refine ⟨A, whiskerLeftIso _ (ρ_ _) ≪≫ whiskerRightIso (whiskerLeftIso _ (ρ_ _).symm) _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso _ (coevHeadNat c ((SwapWord.comp w (.id L)).eval obj)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerLeftIso _ (ρ_ _).symm, ?_⟩
  convert PairNormal.Reduces.cons
    (f := Layer.of (ElbowLayer.coev L))
    (.mk (PairNormal.Advances.coev (⟨n, P, w⟩ : PairNormal a b L) (.id L) (.id _))) (.nil _)
    using 1
  ext
  simp only [Layer.shiftedIso, ElbowLayer.shiftedIso, PairNormal.evalAppendWord,
    PairNormal.evalAddPair, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  dsimp only [Layers.eval, Layer.eval, ElbowLayer.eval, PairNormal.eval, SwapWord.eval, pairsHom,
    pairList, A]
  bicategory

/-- Circles and pairs behind them reduce to a normal form in which a shuffle is itself. -/
theorem exists_reduces_coevsPath (k : ℕ) : ∀ Q : List Unit,
    ∃ (P : List Unit) (w : SwapWord (pairList a b P) (pairList a b Q))
      (θ : (⟨0, [], .id []⟩ : PairNormal a b []).eval obj e c ≫
          (coevsPath a b k Q).eval obj (ElbowLayer.eval obj e c) ≅
        (⟨k, P, w⟩ : PairNormal a b (pairList a b Q)).eval obj e c),
      PairNormal.Reduces φ ⟨0, [], .id []⟩ (coevsPath a b k Q) ⟨k, P, w⟩ θ ∧
      ∀ σ, θ.symm ≪≫ whiskerLeftIso _ (coevsAuto obj e c σ Q) ≪≫ θ = whiskerRightIso σ _
  | [] => by
    obtain ⟨w, m, θ, hθ, he⟩ := exists_reduces_circlesPath (φ := φ) (obj := obj) k
    refine ⟨[], w, θ, hθ, fun σ => conj_circles θ _ _ _ σ he ?_⟩
    simp [PairNormal.closedIso, ← whisker_exchange_assoc]
  | _ :: Q => by
    obtain ⟨P, w, θ, hθ, he⟩ := exists_reduces_coevsPath k Q
    obtain ⟨w', ι, hι⟩ := exists_reduces_coev (φ := φ) (obj := obj) (e := e) (c := c) k P w
    refine ⟨() :: P, w', _, hθ.append hι, fun σ => ?_⟩
    refine (conj_whisker _ _ (coevsAuto obj e c σ Q) θ θ _ _).trans ?_
    rw [he]
    exact conj_step_behind ι σ

variable {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b) (d : ElbowIsos obj a b e c)
  (hR : ∀ {L L' : List O} {p q : Layers (ElbowLayer a b) L L'} (m : ElbowMove a b p q),
    PairNormal.IsRobust φ (m.eval d))

include H in
/-- A compatible automorphism of circles with pairs behind them is a shuffle of the circles. -/
theorem exists_coevsAuto {k : ℕ} {Q : List Unit}
    {m : (coevsPath a b k Q).eval obj (ElbowLayer.eval obj e c) ≅
      (coevsPath a b k Q).eval obj (ElbowLayer.eval obj e c)}
    (hm : PairNormal.Compatible φ m) :
    ∃ σ, IsShuffle (c ≫ e) σ ∧ m = coevsAuto obj e c σ Q := by
  obtain ⟨P, w, θ, hθ, hσ⟩ := exists_reduces_coevsPath (φ := φ) (obj := obj) k Q
  have h := hm hθ hθ
  generalize hr : θ.symm ≪≫ whiskerLeftIso _ m ≪≫ θ = ρ at h
  cases h with
  | @mk _ _ _ _ _ σ hsh g mv =>
    refine ⟨σ, hsh, ?_⟩
    obtain ⟨l⟩ := SwapMove.nonempty_of_position_eq (p := g) (q := .id P) (by
      funext i
      have h₀ := congrFun mv.position_eq (2 * i)
      simp only [SwapWord.position, Function.comp_apply] at h₀
      have := w.position_bijective.1 h₀
      rw [(SwapWord.position_double g i).1] at this
      simp only [SwapWord.position, id_eq]
      omega)
    rw [gaugeIso_eq H mv (g' := .id P) (.leftUnit w) l, gaugeIso_id] at hr
    have he := congrArg Iso.hom (hr.trans (show _ = θ.symm ≪≫
      whiskerLeftIso _ (coevsAuto obj e c σ Q) ≪≫ θ by rw [hσ]; ext; simp))
    simp only [Iso.trans_hom, Iso.symm_hom, cancel_epi, cancel_mono, whiskerLeftIso_hom] at he
    refine Iso.ext (whiskerLeft_injective_of_iso (g := 𝟙 (unit : M)) ?_ he)
    exact λ_ _ ≪≫ λ_ _ ≪≫ λ_ _

/-- The insertion of a pair behind the empty path is in front of it. -/
theorem coevHeadPathIso_nil (L : List O) :
    coevHeadPathIso obj e c (.nil L : Layers (ElbowLayer a b) L L) = Iso.refl _ := by
  have hT : (((Layers.nil L : Layers (ElbowLayer a b) L L).lift b).evalLift obj
        (ElbowLayer.eval obj e c) a ≪≫
      tensorIso (Iso.refl _) ((Layers.nil L).evalLift obj (ElbowLayer.eval obj e c) b)).symm =
      tensorIso (Iso.refl _) (tensorId (obj b) (nest obj L)) ≪≫
        tensorId (obj a) (tensorObj (obj b) (nest obj L)) := rfl
  simp only [coevHeadPathIso]
  rw [hT]
  change _ ≪≫ _ ≪≫ coevHeadNat c (𝟙 (nest obj L)) ≪≫ _ = _
  rw [coevHeadNat_id]
  generalize tensorIso (Iso.refl (𝟙 (obj a))) (tensorId (obj b) (nest obj L)) ≪≫
    tensorId (obj a) (tensorObj (obj b) (nest obj L)) = T
  ext
  simp [BicatSquare.changeSides, BicatSquare.idSides, Layers.evalAppend, Layers.eval, Layer.eval,
    ElbowLayer.eval]
  bicategory

include H hφ hab hR in
/-- The interchange of an inserted pair with a path is robust. -/
theorem isRobust_coevHeadPathIso : ∀ {L L' : List O} (p : Layers (ElbowLayer a b) L L'),
    PairNormal.IsRobust φ (coevHeadPathIso obj e c p)
  | _, _, .nil L => by
    rw [coevHeadPathIso_nil]
    exact PairNormal.isRobust_refl H hφ _
  | _, _, .cons f p => by
    rw [coevHeadPathIso_cons d]
    exact ((isRobust_coevHeadPathIso p).prepend H hφ hab f).trans hab (hR _)

include H hφ hab in
/-- The two bracketings of three paths differ by a robust cell. -/
theorem isRobust_appendAssocIso : ∀ {L L' L'' L₃ : List O} (p : Layers (ElbowLayer a b) L L')
    (q : Layers (ElbowLayer a b) L' L'') (r : Layers (ElbowLayer a b) L'' L₃),
    PairNormal.IsRobust φ
      (appendAssocIso (obj := obj) (hom := ElbowLayer.eval obj e c) p q r)
  | _, _, _, _, .nil _, _, _ => PairNormal.isRobust_refl H hφ _
  | _, _, _, _, .cons f p, q, r => (isRobust_appendAssocIso p q r).prepend H hφ hab f

/-- A removal bent at both letters is an insertion behind what followed it. -/
def bendPairIso {L L' : List O} (p : Layers (ElbowLayer a b) L L') :
    (bendSnd (bendFst (.cons (.of (.ev L)) p))).eval obj (ElbowLayer.eval obj e c) ≅
      (p.append (.single (.of (.coev L')))).eval obj (ElbowLayer.eval obj e c) :=
  whiskerLeftIso _ (Layers.liftIso obj (ElbowLayer.eval obj e c) a (q := p.lift b)
      (frontIso ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval d) (p.lift b))) ≪≫
    (coevHeadPathIso obj e c p).symm

include H hφ hab hR in
/-- A removal bent at both letters is so by a robust cell. -/
theorem isRobust_bendPairIso {L L' : List O} (p : Layers (ElbowLayer a b) L L') :
    PairNormal.IsRobust φ (bendPairIso d p) :=
  ((((hR _).append H hφ hab _).lift a).prepend H hφ hab _).trans hab
    ((isRobust_coevHeadPathIso H hφ hab d hR p).symm H)

/-- Two commuting squares give a third. -/
theorem trans_trans_symm_eq {C : Type u} [Category.{v} C] {X X' Y Y' Z Z' : C} (A : X ≅ X')
    {B : X' ≅ Y'} {B' : X ≅ Y} {N : Y ≅ Y'} {D : Z ≅ Y} {D' : Z' ≅ Y'} {K : Z ≅ Z'}
    (h : A ≪≫ B = B' ≪≫ N) (h' : K ≪≫ D' = D ≪≫ N) :
    A ≪≫ (B ≪≫ D'.symm) = (B' ≪≫ D.symm) ≪≫ K := by
  rw [← Iso.trans_assoc, h, Iso.trans_assoc, Iso.trans_assoc]
  congr 1
  ext
  have e := congrArg Iso.hom h'
  simp only [Iso.trans_hom] at e
  simp [← reassoc_of% e, Iso.eq_inv_comp]

/-- A cell behind a removal is bent to the cell in front of an insertion. -/
theorem bendPairIso_natural {L L' : List O} {p q : Layers (ElbowLayer a b) L L'}
    (n : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)) :
    bendSndIso (bendFstIso (p := .cons (.of (.ev L)) p) (q := .cons (.of (.ev L)) q)
        (whiskerLeftIso _ n)) ≪≫ bendPairIso d q =
      bendPairIso d p ≪≫ frontIso n (.single (.of (.coev L'))) := by
  have h₁ := behindIso_comm ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval d)
    (Layers.liftIso obj (ElbowLayer.eval obj e c) b n)
  rw [behindIso_nil, behindIso_cons, behindIso_cons, behindIso_cons, behindIso_nil,
    ← Layers.liftIso_prepend] at h₁
  have h₂ := congrArg (Layers.liftIso obj (ElbowLayer.eval obj e c) a) h₁
  replace h₂ := ((Layers.liftIso_trans (p := bendFst (.cons (.of (.ev L)) p))
      (q := bendFst (.cons (.of (.ev L)) q)) (r := q.lift b) a _ _).symm.trans h₂).trans
    (Layers.liftIso_trans (p := bendFst (.cons (.of (.ev L)) p)) (q := p.lift b)
      (r := q.lift b) a _ _)
  have h₃ := congrArg (whiskerLeftIso
    ((Layer.of (ElbowLayer.coev (a := a) (b := b) L)).eval obj (ElbowLayer.eval obj e c))) h₂
  have hw : ∀ {x y z : M} (f : x ⟶ y) {g g' g'' : y ⟶ z} (η : g ≅ g') (θ : g' ≅ g''),
      whiskerLeftIso f (η ≪≫ θ) = whiskerLeftIso f η ≪≫ whiskerLeftIso f θ := by
    intros
    ext
    simp
  rw [hw, hw] at h₃
  exact trans_trans_symm_eq _ h₃ (by
    simpa only [frontIso, Iso.trans_assoc] using coevHeadPathIso_natural n)

include H hφ hab d hR in
/-- A robust automorphism of pairs removed before inserted ones is a shuffle of the circles. -/
theorem exists_evsAuto (k : ℕ) : ∀ (P Q : List Unit)
    (m : Layers.eval obj (ElbowLayer.eval obj e c) ((evsPath a b P).append (coevsPath a b k Q)) ≅
      Layers.eval obj (ElbowLayer.eval obj e c) ((evsPath a b P).append (coevsPath a b k Q))),
    PairNormal.IsRobust φ m →
    ∃ σ, IsShuffle (c ≫ e) σ ∧ m = behindIso (evsPath a b P) (coevsAuto obj e c σ Q)
  | [], Q, m, hm => by
    obtain ⟨σ, hσ, h⟩ := exists_coevsAuto (φ := φ) H (k := k) (Q := Q) (m := m) hm.compatible
    exact ⟨σ, hσ, h.trans (behindIso_nil _).symm⟩
  | u :: P, Q, m, hm => by
    let X := (evsPath a b P).append (coevsPath a b k Q)
    let μ := bendPairIso (obj := obj) d (L := pairList a b P) X
    let ν := appendAssocIso (obj := obj) (hom := ElbowLayer.eval obj e c) (evsPath a b P)
      (coevsPath a b k Q) (.single (.of (.coev (pairList a b Q))))
    have hF : PairNormal.IsRobust φ (bendSndIso (bendFstIso
        (p := .cons (.of (.ev (pairList a b P))) X) (q := .cons (.of (.ev (pairList a b P))) X)
          m)) :=
      ((((hm.lift b).prepend H hφ hab (.swap a b _)).prepend H hφ hab (.of (.coev _))).lift
        a).prepend H hφ hab _
    have hμ := isRobust_bendPairIso H hφ hab d hR X
    have hν := isRobust_appendAssocIso H hφ hab (evsPath a b P) (coevsPath a b k Q)
      (.single (.of (.coev (pairList a b Q))))
    obtain ⟨σ, hσ, h⟩ := exists_evsAuto k P (() :: Q)
      (ν.symm ≪≫ (μ.symm ≪≫ bendSndIso (bendFstIso m) ≪≫ μ) ≪≫ ν)
      ((hν.symm H).trans hab (((hμ.symm H).trans hab (hF.trans hab hμ)).trans hab hν))
    refine ⟨σ, hσ, ?_⟩
    have h₁ := appendAssocIso_natural (evsPath a b P) (coevsAuto obj e c σ Q)
      (.single (.of (.coev (pairList a b Q))))
    have h₂ : ν ≪≫ behindIso (evsPath a b P) (coevsAuto obj e c σ (() :: Q)) =
        (μ.symm ≪≫ bendSndIso (bendFstIso m) ≪≫ μ) ≪≫ ν := by
      rw [← h]
      ext
      simp
    have h₃ := (bendPairIso_natural d (behindIso (evsPath a b P) (coevsAuto obj e c σ Q))).trans
      (congrArg (μ ≪≫ ·) (Iso.ext (cancel_mono ν.hom |>.1 (congrArg Iso.hom (h₁.trans h₂)))))
    rw [behindIso_cons]
    refine (eq_of_bendFst d (eq_of_bendSnd d (Iso.ext (cancel_mono μ.hom |>.1 ?_)))).symm
    exact congrArg Iso.hom (h₃.trans (Iso.self_symm_id_assoc μ _))

/-- An exchange of letters is undone by an exchange, in both orders up to moves. -/
theorem exists_exchange_undone {L L' : List O} {f : Layer (ElbowLayer a b) L L'}
    {v : SwapWord L L'} {ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)}
    (h : PairNormal.IsExchangeLayer obj e c f v ι) :
    ∃ f' : Layer (ElbowLayer a b) L' L,
      Nonempty (ElbowMove a b (.cons f' (.single f)) (.nil _)) ∧
        Nonempty (ElbowMove a b (.cons f (.single f')) (.nil _)) := by
  induction h with
  | swap x y L =>
    exact ⟨.swap y x L, ⟨.ofMove (.involution y x L)⟩, ⟨.ofMove (.involution x y L)⟩⟩
  | cons x _ ih =>
    obtain ⟨f', ⟨μ⟩, ⟨μ'⟩⟩ := ih
    exact ⟨.cons x f', ⟨.lift x μ⟩, ⟨.lift x μ'⟩⟩

include H hφ hab d hR in
/-- If robust automorphisms of a path before circles shuffle the circles, they still do so with
an exchange before the path. -/
theorem exists_shuffle_cons (k : ℕ) {L L' : List O} {f : Layer (ElbowLayer a b) L L'}
    {v : SwapWord L L'} {ι : v.eval obj ≅ f.eval obj (ElbowLayer.eval obj e c)}
    (hf : PairNormal.IsExchangeLayer obj e c f v ι) {p : Layers (ElbowLayer a b) L' []}
    (hp : ∀ m : (p.append (circlesPath a b k)).eval obj (ElbowLayer.eval obj e c) ≅
        (p.append (circlesPath a b k)).eval obj (ElbowLayer.eval obj e c),
      PairNormal.IsRobust φ m → ∃ σ, IsShuffle (c ≫ e) σ ∧
        m = behindIso p (coevsAuto obj e c σ []))
    (m : (((Layers.cons f p).append (circlesPath a b k)).eval obj (ElbowLayer.eval obj e c)) ≅
      (((Layers.cons f p).append (circlesPath a b k)).eval obj (ElbowLayer.eval obj e c)))
    (hm : PairNormal.IsRobust φ m) :
    ∃ σ, IsShuffle (c ≫ e) σ ∧ m = behindIso (.cons f p) (coevsAuto obj e c σ []) := by
  obtain ⟨f', ⟨μ⟩, ⟨μ'⟩⟩ := exists_exchange_undone hf
  let X := p.append (circlesPath a b k)
  let F := frontIso (μ.eval d) X
  have hF : PairNormal.IsRobust φ F := (hR μ).append H hφ hab X
  let m₂ : (Layers.cons f' (Layers.cons f X)).eval obj (ElbowLayer.eval obj e c) ≅
      (Layers.cons f' (Layers.cons f X)).eval obj (ElbowLayer.eval obj e c) := whiskerLeftIso _ m
  have hm₂ : PairNormal.IsRobust φ m₂ := hm.prepend H hφ hab f'
  obtain ⟨σ, hσ, h⟩ := hp (F.symm ≪≫ m₂ ≪≫ F) ((hF.symm H).trans hab (hm₂.trans hab hF))
  refine ⟨σ, hσ, ?_⟩
  have h₁ := behindIso_comm (μ.eval d) (behindIso p (coevsAuto obj e c σ []))
  rw [behindIso_nil, behindIso_cons, behindIso_cons, behindIso_nil] at h₁
  have h₂ := h₁.trans (congrArg (F ≪≫ ·) h.symm) |>.trans (Iso.self_symm_id_assoc F _)
  have h₃ := congrArg Iso.hom h₂
  rw [behindIso_cons]
  refine Iso.ext (whiskerLeft_injective_of_iso
    (whiskerLeftIso (f.eval obj (ElbowLayer.eval obj e c)) (ρ_ _).symm ≪≫ μ'.eval d) ?_).symm
  exact (cancel_mono F.hom).1 h₃

include H hφ hab d hR in
/-- If robust automorphisms of a path before circles shuffle the circles, they still do so with a
path of exchanges before the path. -/
theorem exists_shuffle_exchangePath (k : ℕ) {L L' : List O}
    {q : Layers (ElbowLayer a b) L L'} {u : SwapWord L L'}
    {ι : u.eval obj ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (hq : PairNormal.IsExchangePath obj e c q u ι) : ∀ (r : Layers (ElbowLayer a b) L' []),
      (∀ n : (r.append (circlesPath a b k)).eval obj (ElbowLayer.eval obj e c) ≅
          (r.append (circlesPath a b k)).eval obj (ElbowLayer.eval obj e c),
        PairNormal.IsRobust φ n → ∃ σ, IsShuffle (c ≫ e) σ ∧
          n = behindIso r (coevsAuto obj e c σ [])) →
      ∀ n : ((q.append r).append (circlesPath a b k)).eval obj (ElbowLayer.eval obj e c) ≅
          ((q.append r).append (circlesPath a b k)).eval obj (ElbowLayer.eval obj e c),
        PairNormal.IsRobust φ n → ∃ σ, IsShuffle (c ≫ e) σ ∧
          n = behindIso (q.append r) (coevsAuto obj e c σ []) := by
  induction hq with
  | nil L => exact fun r hr => hr
  | cons hf _ ih => exact fun r hr n hn => exists_shuffle_cons H hφ hab d hR k hf (ih r hr) n hn
  | move _ _ ih => exact ih

end CobordismLow
