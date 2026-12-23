import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.BaseShuffle
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.PathColours

/-!
# Paths without insertions shuffle circles

A path of elbow layers without insertions, ending in the empty list, is a move away from exchanges
followed by removals at the head. So a robust automorphism of it followed by circles is a shuffle
of the circles.

## Main results

* `CobordismLow.exists_elbowMove_evsPath`: paths without insertions.
* `CobordismLow.exists_shuffle_of_coevFree`: their robust automorphisms before circles.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory SymmetricMonoidalComputad

universe w v u o k

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- A removal at the head moves behind a path. -/
theorem exists_elbowMove_ev : ∀ {L L' : List O} (p : Layers (ElbowLayer a b) L L'),
    Nonempty (ElbowMove a b (((p.lift b).lift a).append (.single (.of (.ev L'))))
      (.cons (.of (.ev L)) p))
  | _, _, .nil L => ⟨.ofMove (.refl _)⟩
  | _, _, .cons g p => by
    obtain ⟨m⟩ := exists_elbowMove_ev p
    exact ⟨.trans (.prepend _ m) (.append (.natEv g) p)⟩

/-- A move behind a path. -/
theorem exists_elbowMove_behind : ∀ {L L' L'' : List O} (r : Layers (ElbowLayer a b) L L')
    {p q : Layers (ElbowLayer a b) L' L''}, ElbowMove a b p q →
    Nonempty (ElbowMove a b (r.append p) (r.append q))
  | _, _, _, .nil _, _, _, m => ⟨m⟩
  | _, _, _, .cons g r, _, _, m => (exists_elbowMove_behind r m).map (.prepend g)

/-- A layer without insertion is an exchange, or a move away from exchanges and a removal at the
head. -/
theorem exists_exchange_or_evHead {K : Type k}
    (col : ∀ {L L' : List O}, ElbowLayer a b L L' → List K)
    (hcoev : ∀ L, col (ElbowLayer.coev L) ≠ []) {L L' : List O}
    (f : Layer (ElbowLayer a b) L L') (hf : layerColours col f = []) :
    (∃ v ι, PairNormal.IsExchangeLayer obj e c f v ι) ∨
      ∃ q : Layers (ElbowLayer a b) L (a :: b :: L'),
        (∃ u ι, PairNormal.IsExchangePath obj e c q u ι) ∧
          Nonempty (ElbowMove a b (.single f) (q.append (.single (.of (.ev L'))))) := by
  induction f with
  | swap x y L => exact .inl ⟨_, _, .swap x y L⟩
  | of g =>
    cases g with
    | ev L => exact .inr ⟨.nil _, ⟨_, _, .nil _⟩, ⟨.ofMove (.refl _)⟩⟩
    | coev => exact absurd hf (hcoev _)
  | @cons x L L' f ih =>
    rcases ih hf with ⟨v, ι, h⟩ | ⟨q, ⟨u, ι, h⟩, ⟨m⟩⟩
    · exact .inl ⟨_, _, .cons x h⟩
    have hs := (PairNormal.IsExchangeLayer.swap (obj := obj) (a := a) (b := b) (e := e) (c := c)
      x b L').cons a
    refine .inr ⟨(q.lift x).append (.cons (.swap x a (b :: L'))
      (.single (.cons a (.swap x b L')))),
      ⟨_, _, (h.lift x).append (.cons (.swap x a (b :: L')) (.cons hs (.nil _)))⟩, ?_⟩
    have h₁ : Nonempty (ElbowMove a b ((q.lift x).append (.single (.cons x (.of (.ev L')))))
        (((q.lift x).append (.cons (.swap x a (b :: L')) (.single (.cons a (.swap x b L'))))).append
          (.single (.of (.ev (x :: L')))))) := by
      rw [Layers.append_assoc]
      exact exists_elbowMove_behind (q.lift x) (.symm (.slideEv x L'))
    obtain ⟨m'⟩ := h₁
    have h₂ : (q.append (.single (.of (.ev L')))).lift x =
        (q.lift x).append (.single (.cons x (.of (.ev L')))) := Layers.lift_append x q _
    exact ⟨.trans (h₂ ▸ m.lift x) m'⟩

/-- A path without insertions to the empty list is a move away from exchanges followed by removals
at the head. -/
theorem exists_elbowMove_evsPath {K : Type k}
    (col : ∀ {L L' : List O}, ElbowLayer a b L L' → List K)
    (hcoev : ∀ L, col (ElbowLayer.coev L) ≠ []) : ∀ {L : List O}
    (p : Layers (ElbowLayer a b) L []), pathColours col p = [] →
    ∃ (P : List Unit) (q : Layers (ElbowLayer a b) L (pairList a b P)),
      (∃ u ι, PairNormal.IsExchangePath obj e c q u ι) ∧
        Nonempty (ElbowMove a b p (q.append (evsPath a b P)))
  | _, .nil _, _ => ⟨[], .nil _, ⟨_, _, .nil _⟩, ⟨.ofMove (.refl _)⟩⟩
  | _, .cons (L' := L₁) f p, hp => by
    obtain ⟨hf, hp⟩ := List.append_eq_nil_iff.1 hp
    obtain ⟨P, q', ⟨u', ι', hq'⟩, ⟨m'⟩⟩ := exists_elbowMove_evsPath col hcoev p hp
    rcases exists_exchange_or_evHead (obj := obj) (e := e) (c := c) col hcoev f hf with
      ⟨v, ι, hv⟩ | ⟨q, ⟨u, ι, hq⟩, ⟨m⟩⟩
    · exact ⟨P, .cons f q', ⟨_, _, .cons hv hq'⟩, ⟨.prepend f m'⟩⟩
    refine ⟨() :: P, q.append ((q'.lift b).lift a), ⟨_, _, hq.append ((hq'.lift b).lift a)⟩,
      ?_⟩
    obtain ⟨μ⟩ := exists_elbowMove_ev q'
    have h₁ : (q.append (.single (.of (.ev L₁)))).append (q'.append (evsPath a b P)) =
        q.append ((Layers.cons (.of (.ev L₁)) q').append (evsPath a b P)) := by
      rw [Layers.append_assoc]
    have h₂ : (q.append ((q'.lift b).lift a)).append (evsPath a b (() :: P)) =
        q.append ((((q'.lift b).lift a).append (.single (.of (.ev (pairList a b P))))).append
          (evsPath a b P)) := by
      rw [Layers.append_assoc, Layers.append_assoc]
    obtain ⟨μ'⟩ := exists_elbowMove_behind q
      ((ElbowMove.symm μ).append (evsPath a b P))
    exact ⟨.trans (.trans (.prepend f m') (m.append _)) (h₁ ▸ h₂.symm ▸ μ')⟩

variable {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}

/-- Given the swallowtail, a robust automorphism of a path without insertions followed by circles
is a shuffle of the circles. -/
theorem exists_shuffle_of_coevFree (hab : a ≠ b)
    (hsw : (zigzagCoevIso e (c ≫ braiding (obj a) (obj b))).hom ≫
        (c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ φ.hom (𝟙 (𝟙 (obj a))) =
      (c ≫ braiding (obj a) (obj b)) ◁ tensorHom₂ (𝟙 (𝟙 (obj b))) φ'.hom)
    {K : Type k} (col : ∀ {L L' : List O}, ElbowLayer a b L L' → List K)
    (hcoev : ∀ L, col (ElbowLayer.coev L) ≠ []) (k : ℕ) {L : List O}
    (p : Layers (ElbowLayer a b) L []) (hp : pathColours col p = [])
    (m : (p.append (circlesPath a b k)).eval obj (ElbowLayer.eval obj e c) ≅
      (p.append (circlesPath a b k)).eval obj (ElbowLayer.eval obj e c))
    (hm : PairNormal.IsRobust φ m) :
    ∃ σ, IsShuffle (c ≫ e) σ ∧
      m = behindIso p (circlesIso obj e c k ≪≫ σ ≪≫ (circlesIso obj e c k).symm) := by
  have H : GaugeCoherent obj c := gaugeCoherent c
  have hφ : CancelNatural φ := cancelNatural H φ
  let d : ElbowIsos obj a b e c := .ofCusps φ' φ
  have hR : ∀ {L L' : List O} {p q : Layers (ElbowLayer a b) L L'} (n : ElbowMove a b p q),
      PairNormal.IsRobust φ (n.eval d) := PairNormal.isRobust_of_swallowtail H hab hsw
  obtain ⟨P, q, ⟨u, ι, hq⟩, ⟨μ⟩⟩ :=
    exists_elbowMove_evsPath (obj := obj) (e := e) (c := c) col hcoev p hp
  let F := frontIso (μ.eval d) (circlesPath a b k)
  have hF : PairNormal.IsRobust φ F := (hR μ).append H hφ hab _
  obtain ⟨σ, hσ, h⟩ := exists_shuffle_exchangePath H hφ hab d hR k hq (evsPath a b P)
    (exists_evsAuto H hφ hab d hR k P []) (F.symm ≪≫ m ≪≫ F)
      ((hF.symm H).trans hab (hm.trans hab hF))
  refine ⟨σ, hσ, ?_⟩
  have h₁ := behindIso_comm (μ.eval d) (coevsAuto obj e c σ [])
  have h₂ := h₁.trans ((congrArg (F ≪≫ ·) h.symm).trans (Iso.self_symm_id_assoc F _))
  exact Iso.ext ((cancel_mono F.hom).1 (congrArg Iso.hom h₂)).symm

end CobordismLow
