import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.ElementsVertices
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowNerve

/-!
# Fibres of classified fibrations

Two left fibrations that are classified by one functor have equivalent fibres. Here we only need: if
a fibre of the first has one vertex and the second has discrete fibres, then its fibre has one
vertex too. The maps to the objects of a category have discrete fibres.

## Main results

* `ComplementaryLemmas.Spectral.eq_of_isClassifiedBySpaces`
* `ComplementaryLemmas.Spectral.hasDiscreteFibres_twistedDiagonal`
-/

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  InfinityFoundations

noncomputable section

namespace ComplementaryLemmas.Spectral

/-- The edges of `E` over identities join equal vertices. -/
def HasDiscreteFibres {E B : SSet.{u}} (p : E ⟶ B) : Prop :=
  ∀ ⦃x y : E _⦋0⦌⦄ (e : Edge x y), p.app _ e.edge = B.σ 0 (p.app _ x) → x = y

/-- Twisted arrows of a category are discrete over their sources and targets. -/
theorem hasDiscreteFibres_twistedDiagonal (D : Type u) [Category.{v} D] :
    HasDiscreteFibres (nerve D).twistedDiagonal := by
  intro x y e h
  have key : e.edge = (edgewiseSubdivision.obj (nerve D)).σ 0 x := by
    refine SatakeTheory.eq_of_twistedDiagonal _ _
      (h.trans (σ_naturality_apply (nerve D).twistedDiagonal 0 x).symm) ?_
    conv_rhs => rw [← e.src_eq]
    rfl
  have h' := e.tgt_eq
  rw [key] at h'
  rw [← h']
  exact (δ_comp_σ_self_apply 0 x).symm

/-- Discrete fibres are stable under base change. -/
theorem HasDiscreteFibres.pullback_snd {A B C : SSet.{u}} {f : A ⟶ C} (hf : HasDiscreteFibres f)
    (g : B ⟶ C) : HasDiscreteFibres (pullback.snd f g) := by
  intro x y e h
  have hc {n : ℕ} (z : (pullback f g) _⦋n⦌) :
      f.app _ ((pullback.fst f g).app _ z) = g.app _ ((pullback.snd f g).app _ z) :=
    congrArg (fun k : pullback f g ⟶ C => k.app _ z) pullback.condition
  refine pullback_simplex_ext (hf (e.map (pullback.fst f g)) ?_) ?_
  · exact ((hc e.edge).trans (congrArg (g.app _) h)).trans
      ((σ_naturality_apply g 0 _).trans (congrArg (C.σ 0) (hc x).symm))
  · have h' := (e.map (pullback.snd f g)).tgt_eq
    rw [← h']
    refine Eq.trans ?_ (congrArg (B.δ 0) h).symm
    exact (δ_comp_σ_self_apply 0 _).symm

/-- The edges of an equivalence over a base lie over degenerate edges. -/
theorem exists_edge_of_areNaturallyEquivalentOver {C D S : SSet.{u}} {q : D ⟶ S} {F G : C ⟶ D}
    (h : AreNaturallyEquivalentOver q F G) (k : C _⦋0⦌) :
    ∃ e : Edge (F.app _ k) (G.app _ k), q.app _ e.edge = S.σ 0 ((F ≫ q).app _ k) := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  refine ⟨componentEdge H h₀ h₁ k, ?_⟩
  change (H ≫ q).app (Opposite.op ⦋1⦌) _ = _
  rw [hH]
  exact σ_naturality_apply (F ≫ q) 0 k

/-- Two left fibrations are classified by one functor. If a fibre of the first has one vertex and
the second has discrete fibres, then its fibre has one vertex. -/
theorem eq_of_isClassifiedBySpaces {B E E' : SSet.{w + 1}} {p : E ⟶ B} {p' : E' ⟶ B}
    {F : B ⟶ kanComplexNerve.{w}} (h : IsClassifiedBySpaces p F) (h' : IsClassifiedBySpaces p' F)
    {b : B _⦋0⦌} (hp : ∀ x y : E _⦋0⦌, p.app _ x = b → p.app _ y = b → x = y)
    (hp' : HasDiscreteFibres p') {v v' : E' _⦋0⦌} (hv : p'.app _ v = b) (hv' : p'.app _ v' = b) :
    v = v' := by
  obtain ⟨-, χ, hχ, g, hg, -, e⟩ := h
  obtain ⟨-, χ', hχ', g', hg', e', -⟩ := h'
  let q := classifiedFibration.proj F
  have key {x y : (classifiedFibration F : SSet.{w + 1}) _⦋0⦌} (e : Edge x y)
      (he : q.app _ e.edge = B.σ 0 (q.app _ x)) : g'.app _ x = g'.app _ y :=
    hp' (e.map g') (((congrArg (fun f => f.app _ e.edge) hg').trans he).trans
      (congrArg (B.σ 0) (congrArg (fun f => f.app _ x) hg').symm))
  have k₀ {x : E' _⦋0⦌} (hx : p'.app _ x = b) : q.app _ (χ'.app _ x) = b :=
    (congrArg (fun f => f.app _ x) hχ').trans hx
  have k₁ (x : E' _⦋0⦌) : x = g'.app _ (χ'.app _ x) := by
    obtain ⟨f, hf⟩ := exists_edge_of_areNaturallyEquivalentOver e' x
    exact hp' f hf
  have k₂ (x : E' _⦋0⦌) :
      g'.app _ (χ.app _ (g.app _ (χ'.app _ x))) = g'.app _ (χ'.app _ x) := by
    obtain ⟨f, hf⟩ := exists_edge_of_areNaturallyEquivalentOver e (χ'.app _ x)
    exact key f hf
  have k₃ {x : E' _⦋0⦌} (hx : p'.app _ x = b) : p.app _ (g.app _ (χ'.app _ x)) = b :=
    (congrArg (fun f => f.app _ (χ'.app _ x)) hg).trans (k₀ hx)
  rw [k₁ v, k₁ v', ← k₂ v, ← k₂ v', hp _ _ (k₃ hv) (k₃ hv')]

end ComplementaryLemmas.Spectral
