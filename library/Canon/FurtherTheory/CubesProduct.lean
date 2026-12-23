import Canon.InfinityCat.FinPointedSmash
import Canon.ChainFactorization.HigherCentre
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes
import Canon.ChainFactorization.CubeProduct
import Canon.Lemmas.FactorizationHomology.Properties.Exact

/-!
# Products of families of unions of cubes

For `k + l = n` the product of a rectilinear map of the `k`-cube and one of the `l`-cube is a
rectilinear map of the `n`-cube.  Taken on every pair of cubes, of members and of morphisms, this
gives a map of two variables from the families of unions of `k`-cubes and of `l`-cubes to those
of `n`-cubes, over the smash product of pointed finite sets.

## Main definitions

* `FurtherTheory.CubePairs.joinRect h σ ρ`: the product of two rectilinear maps.
* `FurtherTheory.CubePairs.pairHom h f hf g hg`: the product of two rectilinear morphisms of
  families.
* `FurtherTheory.cubesProduct h`: the product of families of unions of cubes.
-/

universe w

open CategoryTheory FactorizationHomology InfinityCat Topology ChainFactorization
open MonoidalCategory Opposite

noncomputable section

namespace FurtherTheory

variable {k l n : ℕ} (h : k + l = n)

namespace CubePairs

/-! ### Products of rectilinear maps of two cubes -/

/-- The product of a rectilinear map of the `k`-cube and one of the `l`-cube, the coordinates of
the `k`-cube first. -/
def joinRect (σ : RectMap k) (ρ : RectMap l) : RectMap n :=
  ⟨(fun i => Fin.append σ.scale ρ.scale (i.cast h.symm),
    fun i => Fin.append σ.shift ρ.shift (i.cast h.symm)), fun i => by
    dsimp only
    induction i.cast h.symm using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact σ.2 i
    | right i => simp only [Fin.append_right]; exact ρ.2 i⟩

/-- The first `k` coordinates of a point of the `n`-cube. -/
def leftPt (y : Cube n) : Cube k :=
  ⟨fun i => y.1 ((Fin.castAdd l i).cast h), fun _ => y.2 _⟩

/-- The last `l` coordinates of a point of the `n`-cube. -/
def rightPt (y : Cube n) : Cube l :=
  ⟨fun i => y.1 ((Fin.natAdd k i).cast h), fun _ => y.2 _⟩

/-- A point of the cube is determined by its first and its last coordinates. -/
theorem eq_of_leftPt_rightPt {y y' : Cube n} (h₀ : leftPt h y = leftPt h y')
    (h₁ : rightPt h y = rightPt h y') : y = y' := by
  subst h
  refine Subtype.ext (funext fun i => ?_)
  induction i using Fin.addCases with
  | left i => simpa [leftPt] using congrFun (congrArg Subtype.val h₀) i
  | right i => exact congrFun (congrArg Subtype.val h₁) i

/-- The first coordinates of the image under a product. -/
theorem leftPt_joinRect (σ : RectMap k) (ρ : RectMap l) (y : Cube n) :
    leftPt h ((joinRect h σ ρ).apply y) = σ.apply (leftPt h y) := by
  subst h
  refine Subtype.ext (funext fun i => ?_)
  norm_num [leftPt, joinRect, RectMap.apply, RectMap.affine, RectMap.scale, RectMap.shift,
    add_comm]

/-- The last coordinates of the image under a product. -/
theorem rightPt_joinRect (σ : RectMap k) (ρ : RectMap l) (y : Cube n) :
    rightPt h ((joinRect h σ ρ).apply y) = ρ.apply (rightPt h y) := by
  subst h
  refine Subtype.ext (funext fun i => ?_)
  simp [rightPt, joinRect, RectMap.apply, RectMap.affine, RectMap.scale, RectMap.shift]

/-- The product of two composites is the composite of the products. -/
theorem joinRect_comp (σ σ' : RectMap k) (ρ ρ' : RectMap l) :
    joinRect h (σ.comp σ') (ρ.comp ρ') = (joinRect h σ ρ).comp (joinRect h σ' ρ') := by
  subst h
  refine RectMap.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    induction i using Fin.addCases <;>
    simp [joinRect, RectMap.scale, RectMap.shift, RectMap.comp, add_comm]

/-- The product of the two identities is the identity. -/
theorem joinRect_one : joinRect h (RectMap.one : RectMap k) (RectMap.one : RectMap l) =
    RectMap.one := by
  subst h
  refine RectMap.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    induction i using Fin.addCases <;> simp [joinRect, RectMap.scale, RectMap.shift, RectMap.one]

/-- The product depends continuously on the two maps. -/
theorem continuous_joinRect :
    Continuous fun p : RectMap k × RectMap l => joinRect h p.1 p.2 := by
  subst h
  have hs := RectMap.continuous_scale (n := k)
  have hs' := RectMap.continuous_scale (n := l)
  have ht := RectMap.continuous_shift (n := k)
  have ht' := RectMap.continuous_shift (n := l)
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_)
    (continuous_pi fun i => ?_)) _ <;> induction i using Fin.addCases with
  | left i => simp only [Fin.cast_eq_self, Fin.append_left]; fun_prop
  | right i => simp only [Fin.cast_eq_self, Fin.append_right]; fun_prop

/-! ### Products of embeddings of unions of cubes -/

variable {a a' a'' b b' b'' : ℕ}

/-- The cube of the product into which the product of two embeddings sends a pair of cubes. -/
def pairTarget (e : Emb1 (Sum.inl a : Piece k) (Sum.inl a'))
    (e' : Emb1 (Sum.inl b : Piece l) (Sum.inl b')) (c : Fin (a * b)) : Fin (a' * b') :=
  finProdFinEquiv (rectTarget e (finProdFinEquiv.symm c).1,
    rectTarget e' (finProdFinEquiv.symm c).2)

/-- The product of two rectilinear embeddings is injective. -/
theorem injective_pairMap (e : Emb1 (Sum.inl a : Piece k) (Sum.inl a')) (he : e.IsRect)
    (e' : Emb1 (Sum.inl b : Piece l) (Sum.inl b')) (he' : e'.IsRect) :
    Function.Injective (rectMap (pairTarget e e') fun c =>
      joinRect h (rectPart e he (finProdFinEquiv.symm c).1)
        (rectPart e' he' (finProdFinEquiv.symm c).2)) := by
  intro p q hpq
  obtain ⟨hc, hy⟩ := Prod.mk.inj hpq
  obtain ⟨hc₁, hc₂⟩ := Prod.mk.inj (finProdFinEquiv.injective hc)
  have h₀ := congrArg (leftPt h) hy
  have h₁ := congrArg (rightPt h) hy
  simp only [leftPt_joinRect, rightPt_joinRect] at h₀ h₁
  have k₀ : e.map ((finProdFinEquiv.symm p.1).1, leftPt h p.2) =
      e.map ((finProdFinEquiv.symm q.1).1, leftPt h q.2) := by
    rw [map_eq_rectPart e he, map_eq_rectPart e he]
    exact Prod.ext hc₁ h₀
  have k₁ : e'.map ((finProdFinEquiv.symm p.1).2, rightPt h p.2) =
      e'.map ((finProdFinEquiv.symm q.1).2, rightPt h q.2) := by
    rw [map_eq_rectPart e' he', map_eq_rectPart e' he']
    exact Prod.ext hc₂ h₁
  obtain ⟨p₀, t₀⟩ := Prod.mk.inj (e.injective_map k₀)
  obtain ⟨p₁, t₁⟩ := Prod.mk.inj (e'.injective_map k₁)
  exact Prod.ext (finProdFinEquiv.symm.injective (Prod.ext p₀ p₁)) (eq_of_leftPt_rightPt h t₀ t₁)

/-- The product of two rectilinear embeddings of cubes in cubes. -/
def pairEmb (e : Emb1 (Sum.inl a : Piece k) (Sum.inl a')) (he : e.IsRect)
    (e' : Emb1 (Sum.inl b : Piece l) (Sum.inl b')) (he' : e'.IsRect) :
    Emb1 (Sum.inl (a * b) : Piece n) (Sum.inl (a' * b')) :=
  ofRectData (pairTarget e e')
    (fun c => joinRect h (rectPart e he (finProdFinEquiv.symm c).1)
      (rectPart e' he' (finProdFinEquiv.symm c).2))
    (injective_pairMap h e he e' he')

/-- The product of two pieces: a union of cubes with a cube for each pair of their cubes. -/
abbrev pairPiece (n : ℕ) (P : Piece k) (Q : Piece l) : Piece n :=
  Sum.inl (cubeCount P * cubeCount Q)

/-- The product of two rectilinear embeddings of pieces, which are then unions of cubes. -/
def pairPieceEmb : ∀ {P P' : Piece k} {Q Q' : Piece l} (e : Emb1 P P') (_ : e.IsRect)
    (e' : Emb1 Q Q') (_ : e'.IsRect), Emb1 (pairPiece n P Q) (pairPiece n P' Q')
  | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inl _, e, he, e', he' => pairEmb h e he e' he'
  | Sum.inr _, _, _, _, _, he, _, _ => he.elim
  | Sum.inl _, Sum.inr _, _, _, _, he, _, _ => he.elim
  | _, _, Sum.inr _, _, _, _, _, he' => he'.elim
  | _, _, Sum.inl _, Sum.inr _, _, _, _, he' => he'.elim

/-- A product of rectilinear embeddings is rectilinear. -/
theorem isRect_pairPieceEmb {P P' : Piece k} {Q Q' : Piece l} (e : Emb1 P P') (he : e.IsRect)
    (e' : Emb1 Q Q') (he' : e'.IsRect) : (pairPieceEmb h e he e' he').IsRect := by
  match P, P', Q, Q', e, he, e', he' with
  | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inl _, e, he, e', he' =>
    exact isRect_ofRectData _ _ (injective_pairMap h e he e' he')
  | Sum.inr _, _, _, _, _, he, _, _ => exact he.elim
  | Sum.inl _, Sum.inr _, _, _, _, he, _, _ => exact he.elim
  | Sum.inl _, Sum.inl _, Sum.inr _, _, _, _, _, he' => exact he'.elim
  | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inr _, _, _, _, he' => exact he'.elim

/-- The product of the identities is the identity. -/
theorem pairPieceEmb_id {P : Piece k} {Q : Piece l} (he : (Emb1.id P).IsRect)
    (he' : (Emb1.id Q).IsRect) : pairPieceEmb h (Emb1.id P) he (Emb1.id Q) he' = Emb1.id _ := by
  match P, Q, he, he' with
  | Sum.inr _, _, he, _ => exact he.elim
  | Sum.inl _, Sum.inr _, _, he' => exact he'.elim
  | Sum.inl a, Sum.inl b, he, he' =>
    refine Emb1.eq_of_isRect_of_map_eq (isRect_pairPieceEmb h _ he _ he') (IsRectPair.id (a * b)) ?_
    refine ContinuousMap.ext fun p => ?_
    obtain ⟨c, y⟩ := p
    obtain ⟨h₁, h₂⟩ := rectCoeffs_eq _ he (c := (finProdFinEquiv.symm c).1)
      (c' := (finProdFinEquiv.symm c).1) (ρ := RectMap.one) fun y => by rw [RectMap.apply_one]; rfl
    obtain ⟨h₃, h₄⟩ := rectCoeffs_eq _ he' (c := (finProdFinEquiv.symm c).2)
      (c' := (finProdFinEquiv.symm c).2) (ρ := RectMap.one) fun y => by rw [RectMap.apply_one]; rfl
    have hp : rectPart _ he (finProdFinEquiv.symm c).1 = RectMap.one := Subtype.ext h₂
    have hq : rectPart _ he' (finProdFinEquiv.symm c).2 = RectMap.one := Subtype.ext h₄
    change (pairTarget _ _ c, (joinRect h (rectPart _ he _) (rectPart _ he' _)).apply y) = (c, y)
    refine Prod.ext ((congrArg finProdFinEquiv (Prod.ext h₁ h₃)).trans
      (finProdFinEquiv.apply_symm_apply c)) ?_
    exact (congrArg₂ (fun σ ρ => (joinRect h σ ρ).apply y) hp hq).trans
      ((congrArg (RectMap.apply · y) (joinRect_one h)).trans (RectMap.apply_one y))

/-- The product of composites is the composite of the products. -/
theorem pairPieceEmb_comp {P P' P'' : Piece k} {Q Q' Q'' : Piece l} (e : Emb1 P P')
    (e₂ : Emb1 P' P'') (he : e.IsRect) (he₂ : e₂.IsRect) (hc : (e₂.comp e).IsRect)
    (e' : Emb1 Q Q') (e₂' : Emb1 Q' Q'') (he' : e'.IsRect) (he₂' : e₂'.IsRect)
    (hc' : (e₂'.comp e').IsRect) :
    pairPieceEmb h (e₂.comp e) hc (e₂'.comp e') hc' =
      (pairPieceEmb h e₂ he₂ e₂' he₂').comp (pairPieceEmb h e he e' he') := by
  match P, P', P'', Q, Q', Q'', e, e₂, he, he₂, hc, e', e₂', he', he₂', hc' with
  | Sum.inr _, _, _, _, _, _, _, _, he, _, _, _, _, _, _, _ => exact he.elim
  | Sum.inl _, Sum.inr _, _, _, _, _, _, _, he, _, _, _, _, _, _, _ => exact he.elim
  | Sum.inl _, Sum.inl _, Sum.inr _, _, _, _, _, _, _, he₂, _, _, _, _, _, _ => exact he₂.elim
  | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inr _, _, _, _, _, _, _, _, _, _, he', _, _ =>
    exact he'.elim
  | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inl _, Sum.inr _, _, _, _, _, _, _, _, _, he', _, _ =>
    exact he'.elim
  | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inl _, Sum.inl _, Sum.inr _, _, _, _, _, _, _, _, _,
      he₂', _ => exact he₂'.elim
  | Sum.inl a, Sum.inl a', Sum.inl a'', Sum.inl b, Sum.inl b', Sum.inl b'', e, e₂, he, he₂, hc,
      e', e₂', he', he₂', hc' =>
    refine Emb1.eq_of_isRect_of_map_eq (isRect_pairPieceEmb h _ hc _ hc')
      (IsRectPair.comp (isRect_pairPieceEmb h e he e' he')
        (isRect_pairPieceEmb h e₂ he₂ e₂' he₂')) ?_
    refine ContinuousMap.ext fun p => ?_
    obtain ⟨c, y⟩ := p
    obtain ⟨h₁, h₂⟩ := rectCoeffs_eq _ hc (c := (finProdFinEquiv.symm c).1)
      (ρ := (rectPart e₂ he₂ (rectTarget e (finProdFinEquiv.symm c).1)).comp
        (rectPart e he (finProdFinEquiv.symm c).1))
      fun z => ((congrArg e₂.map (map_eq_rectPart e he _ _)).trans
        (map_eq_rectPart e₂ he₂ _ _)).trans (Prod.ext rfl (RectMap.apply_comp ..).symm)
    obtain ⟨h₃, h₄⟩ := rectCoeffs_eq _ hc' (c := (finProdFinEquiv.symm c).2)
      (ρ := (rectPart e₂' he₂' (rectTarget e' (finProdFinEquiv.symm c).2)).comp
        (rectPart e' he' (finProdFinEquiv.symm c).2))
      fun z => ((congrArg e₂'.map (map_eq_rectPart e' he' _ _)).trans
        (map_eq_rectPart e₂' he₂' _ _)).trans (Prod.ext rfl (RectMap.apply_comp ..).symm)
    have hp : rectPart _ hc (finProdFinEquiv.symm c).1 = _ := Subtype.ext h₂
    have hq : rectPart _ hc' (finProdFinEquiv.symm c).2 = _ := Subtype.ext h₄
    change (pairTarget _ _ c, (joinRect h (rectPart _ hc _) (rectPart _ hc' _)).apply y) =
      (pairTarget e₂ e₂' (pairTarget e e' c),
        (joinRect h (rectPart e₂ he₂ (finProdFinEquiv.symm (pairTarget e e' c)).1)
          (rectPart e₂' he₂' (finProdFinEquiv.symm (pairTarget e e' c)).2)).apply
          ((joinRect h (rectPart e he _) (rectPart e' he' _)).apply y))
    have hs : finProdFinEquiv.symm (pairTarget e e' c) =
        (rectTarget e (finProdFinEquiv.symm c).1, rectTarget e' (finProdFinEquiv.symm c).2) :=
      finProdFinEquiv.symm_apply_apply _
    refine Prod.ext ((congrArg finProdFinEquiv (Prod.ext h₁ h₃)).trans
      (congrArg (fun q => finProdFinEquiv (rectTarget e₂ q.1, rectTarget e₂' q.2)) hs).symm) ?_
    refine ((congrArg₂ (fun σ ρ => (joinRect h σ ρ).apply y) hp hq).trans
      ((congrArg (RectMap.apply · y) (joinRect_comp h _ _ _ _)).trans
        (RectMap.apply_comp _ _ _))).trans ?_
    generalize (joinRect h (rectPart e he (finProdFinEquiv.symm c).1)
      (rectPart e' he' (finProdFinEquiv.symm c).2)).apply y = z
    generalize finProdFinEquiv.symm (pairTarget e e' c) = q at hs ⊢
    subst hs
    rfl

/-- The product depends continuously on the two rectilinear embeddings. -/
theorem continuous_pairPieceEmb (P P' : Piece k) (Q Q' : Piece l) :
    Continuous fun e : {e : Emb1 P P' // e.IsRect} × {e : Emb1 Q Q' // e.IsRect} =>
      pairPieceEmb h e.1.1 e.1.2 e.2.1 e.2.2 := by
  match P, P', Q, Q' with
  | Sum.inr _, _, _, _ => exact continuous_iff_continuousAt.2 fun e => e.1.2.elim
  | Sum.inl _, Sum.inr _, _, _ => exact continuous_iff_continuousAt.2 fun e => e.1.2.elim
  | Sum.inl _, Sum.inl _, Sum.inr _, _ => exact continuous_iff_continuousAt.2 fun e => e.2.2.elim
  | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inr _ =>
    exact continuous_iff_continuousAt.2 fun e => e.2.2.elim
  | Sum.inl a, Sum.inl a', Sum.inl b, Sum.inl b' =>
    refine continuous_ofRectData
      (T := {e : Emb1 (Sum.inl a : Piece k) (Sum.inl a') // e.IsRect} ×
        {e : Emb1 (Sum.inl b : Piece l) (Sum.inl b') // e.IsRect})
      (fun e c => pairTarget e.1.1 e.2.1 c)
      (fun e c => joinRect h (rectPart e.1.1 e.1.2 (finProdFinEquiv.symm c).1)
        (rectPart e.2.1 e.2.2 (finProdFinEquiv.symm c).2))
      (fun c => ?_) (fun c => ?_) fun e => ?_
    · exact continuous_of_discreteTopology.comp
        (((continuous_rectTarget _).comp (continuous_subtype_val.comp continuous_fst)).prodMk
          ((continuous_rectTarget _).comp (continuous_subtype_val.comp continuous_snd)))
    · exact (continuous_joinRect h).comp
        (((continuous_rectPart _).comp continuous_fst).prodMk
          ((continuous_rectPart _).comp continuous_snd))
    · exact injective_pairMap h e.1.1 e.1.2 e.2.1 e.2.2

/-- The product of two embeddings is disjoint from another where the first or the second factors
are. -/
theorem disjoint_pairPieceEmb {P₁ P₂ P' : Piece k} {Q₁ Q₂ Q' : Piece l} (e₁ : Emb1 P₁ P')
    (e₂ : Emb1 P₂ P') (he₁ : e₁.IsRect) (he₂ : e₂.IsRect) (f₁ : Emb1 Q₁ Q') (f₂ : Emb1 Q₂ Q')
    (hf₁ : f₁.IsRect) (hf₂ : f₂.IsRect)
    (hd : Disjoint (Set.range e₁.map) (Set.range e₂.map) ∨
      Disjoint (Set.range f₁.map) (Set.range f₂.map)) :
    Disjoint (Set.range (pairPieceEmb h e₁ he₁ f₁ hf₁).map)
      (Set.range (pairPieceEmb h e₂ he₂ f₂ hf₂).map) := by
  match P₁, P₂, P', Q₁, Q₂, Q', e₁, e₂, he₁, he₂, f₁, f₂, hf₁, hf₂, hd with
  | Sum.inr _, _, _, _, _, _, _, _, he, _, _, _, _, _, _ => exact he.elim
  | Sum.inl _, Sum.inr _, _, _, _, _, _, _, _, he, _, _, _, _, _ => exact he.elim
  | Sum.inl _, Sum.inl _, Sum.inr _, _, _, _, _, _, he, _, _, _, _, _, _ => exact he.elim
  | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inr _, _, _, _, _, _, _, _, _, hf, _, _ => exact hf.elim
  | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inl _, Sum.inr _, _, _, _, _, _, _, _, _, hf, _ =>
    exact hf.elim
  | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inl _, Sum.inl _, Sum.inr _, _, _, _, _, _, _, hf, _, _ =>
    exact hf.elim
  | Sum.inl _, Sum.inl _, Sum.inl _, Sum.inl _, Sum.inl _, Sum.inl _, e₁, e₂, he₁, he₂, f₁, f₂,
      hf₁, hf₂, hd =>
    rw [Set.disjoint_left]
    rintro _ ⟨⟨c, y⟩, rfl⟩ ⟨⟨c', y'⟩, hy'⟩
    obtain ⟨ht, hy⟩ := Prod.mk.inj (show (pairTarget e₂ f₂ c', _) = (pairTarget e₁ f₁ c, _)
      from hy')
    obtain ⟨ht₁, ht₂⟩ := Prod.mk.inj (finProdFinEquiv.injective ht)
    have h₀ := congrArg (leftPt h) hy
    have h₁ := congrArg (rightPt h) hy
    simp only [leftPt_joinRect, rightPt_joinRect] at h₀ h₁
    rcases hd with hd | hd
    · refine Set.disjoint_left.1 hd ⟨((finProdFinEquiv.symm c).1, leftPt h y), rfl⟩
        ⟨((finProdFinEquiv.symm c').1, leftPt h y'), ?_⟩
      exact (map_eq_rectPart e₂ he₂ _ _).trans
        ((congrArg₂ Prod.mk ht₁ h₀).trans (map_eq_rectPart e₁ he₁ _ _).symm)
    · refine Set.disjoint_left.1 hd ⟨((finProdFinEquiv.symm c).2, rightPt h y), rfl⟩
        ⟨((finProdFinEquiv.symm c').2, rightPt h y'), ?_⟩
      exact (map_eq_rectPart f₂ hf₂ _ _).trans
        ((congrArg₂ Prod.mk ht₂ h₁).trans (map_eq_rectPart f₁ hf₁ _ _).symm)


/-! ### Products of families and of their morphisms -/

variable {X X' X'' : FrFam.{w} k} {Y Y' Y'' : FrFam.{w} l}

/-- The product of two families of unions of cubes: a union for every pair of members, numbered
lexicographically, with a cube for every pair of their cubes. -/
abbrev pairFam (n : ℕ) (X : FrFam.{w} k) (Y : FrFam.{w} l) : FrFam.{w} n :=
  FrFam.of fun z : Fin (X.card * Y.card) =>
    pairPiece n (X.piece (finProdFinEquiv.symm z).1) (Y.piece (finProdFinEquiv.symm z).2)

/-- The index map of a product of morphisms: the smash product of those of the factors. -/
def pairIndex (f : X ⟶ X') (g : Y ⟶ Y') : Fin (X.card * Y.card) →
    Option (Fin (X'.card * Y'.card)) :=
  FinPtd.smash.{w}.map (((FrFam.indexFunctor k).map f, (FrFam.indexFunctor l).map g) :
    ((FrFam.indexFunctor k).obj X, (FrFam.indexFunctor l).obj Y) ⟶
      ((FrFam.indexFunctor k).obj X', (FrFam.indexFunctor l).obj Y'))

/-- A pair goes to a pair exactly where both components go there. -/
theorem pairIndex_eq_some {f : X ⟶ X'} {g : Y ⟶ Y'} {z : Fin (X.card * Y.card)}
    {z' : Fin (X'.card * Y'.card)} (h : pairIndex f g z = some z') :
    (f.1 (finProdFinEquiv.symm z).1).index = some (finProdFinEquiv.symm z').1 ∧
      (g.1 (finProdFinEquiv.symm z).2).index = some (finProdFinEquiv.symm z').2 := by
  obtain ⟨i, hi, hj⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨j, hj', rfl⟩ := Option.map_eq_some_iff.1 hj
  have e := Equiv.symm_apply_apply finProdFinEquiv (i, j)
  exact ⟨hi.trans (congrArg some (congrArg Prod.fst e).symm),
    hj'.trans (congrArg some (congrArg Prod.snd e).symm)⟩

open Classical in
/-- The embedding of the pair `z` in the pair `z'` under a product of morphisms, where there is
one. -/
def pairData (f : X ⟶ X') (hf : FrFam.Hom.IsRectilinear f) (g : Y ⟶ Y')
    (hg : FrFam.Hom.IsRectilinear g) (z : Fin (X.card * Y.card)) (z' : Fin (X'.card * Y'.card)) :
    Option (Emb1 ((pairFam n X Y).piece z) ((pairFam n X' Y').piece z')) :=
  if hz : (f.1 (finProdFinEquiv.symm z).1).index = some (finProdFinEquiv.symm z').1 ∧
      (g.1 (finProdFinEquiv.symm z).2).index = some (finProdFinEquiv.symm z').2 then
    some (pairPieceEmb h (slotEmb _ hz.1) (isRect_slotEmb (hf _) hz.1) (slotEmb _ hz.2)
      (isRect_slotEmb (hg _) hz.2))
  else none

/-- The embedding of the pair `z` in the pair `z'`, where both components go there. -/
theorem pairData_eq {f : X ⟶ X'} (hf : FrFam.Hom.IsRectilinear f) {g : Y ⟶ Y'}
    (hg : FrFam.Hom.IsRectilinear g) {z : Fin (X.card * Y.card)} {z' : Fin (X'.card * Y'.card)}
    (hx : (f.1 (finProdFinEquiv.symm z).1).index = some (finProdFinEquiv.symm z').1)
    (hy : (g.1 (finProdFinEquiv.symm z).2).index = some (finProdFinEquiv.symm z').2) :
    pairData h f hf g hg z z' = some (pairPieceEmb h (slotEmb _ hx) (isRect_slotEmb (hf _) hx)
      (slotEmb _ hy) (isRect_slotEmb (hg _) hy)) :=
  dif_pos ⟨hx, hy⟩

/-- The slots of a product of morphisms have disjoint images. -/
theorem isDisjoint_pairData (f : X ⟶ X') (hf : FrFam.Hom.IsRectilinear f) (g : Y ⟶ Y')
    (hg : FrFam.Hom.IsRectilinear g) :
    FrFam.Slot.IsDisjoint (X := pairFam n X Y) (Y := pairFam n X' Y')
      fun z => FrFam.Slot.ofOption (pairIndex f g z) (pairData h f hf g hg z) := by
  refine FrFam.Slot.isDisjoint_ofOption (X := pairFam n X Y) (Y := pairFam n X' Y') _ _
    fun z₁ z₂ z' ε ε' hne h₁ h₂ he he' => ?_
  obtain ⟨hx₁, hy₁⟩ := pairIndex_eq_some h₁
  obtain ⟨hx₂, hy₂⟩ := pairIndex_eq_some h₂
  obtain rfl := Option.some_injective _ ((pairData_eq h hf hg hx₁ hy₁).symm.trans he)
  obtain rfl := Option.some_injective _ ((pairData_eq h hf hg hx₂ hy₂).symm.trans he')
  refine disjoint_pairPieceEmb h _ _ _ _ _ _ _ _ ?_
  by_cases hi : (finProdFinEquiv.symm z₁).1 = (finProdFinEquiv.symm z₂).1
  · have hj : (finProdFinEquiv.symm z₁).2 ≠ (finProdFinEquiv.symm z₂).2 := fun hj =>
      hne (finProdFinEquiv.symm.injective (Prod.ext hi hj))
    exact Or.inr (g.2 _ _ _ _ _ hj (eq_slotEmb _ hy₁) (eq_slotEmb _ hy₂))
  · exact Or.inl (f.2 _ _ _ _ _ hi (eq_slotEmb _ hx₁) (eq_slotEmb _ hx₂))

/-- The product `ρ (f, g)` of rectilinear morphisms `f` of families of unions of `k`-cubes and `g`
of families of unions of `l`-cubes: a pair `(i, j)` of members goes to `(f i, g j)` by the products
of the maps of their cubes, and to the base point where `f` or `g` does.

See more: lurie-ha p.768
Convention: Construction 5.1.2.1 on unions of cubes, a pair having a cube for each pair of cubes; pairs are numbered lexicographically, as in InfinityCat.FinPtd.smash; coordinates of k-cubes come first; outside the source's domain, pairs with a manifold get zero cubes. -/
def pairHom (f : X ⟶ X') (hf : FrFam.Hom.IsRectilinear f) (g : Y ⟶ Y')
    (hg : FrFam.Hom.IsRectilinear g) : pairFam n X Y ⟶ pairFam n X' Y' :=
  (⟨fun z => FrFam.Slot.ofOption (pairIndex f g z) (pairData h f hf g hg z),
    isDisjoint_pairData h f hf g hg⟩ : FrFam.Hom _ _)

/-- The embedding of a product is defined where its index map is. -/
theorem pairData_ne_none {f : X ⟶ X'} (hf : FrFam.Hom.IsRectilinear f) {g : Y ⟶ Y'}
    (hg : FrFam.Hom.IsRectilinear g) {z : Fin (X.card * Y.card)} {z' : Fin (X'.card * Y'.card)}
    (hz : pairIndex f g z = some z') : pairData h f hf g hg z z' ≠ none := fun hn =>
  Option.some_ne_none _
    ((pairData_eq h hf hg (pairIndex_eq_some hz).1 (pairIndex_eq_some hz).2).symm.trans hn)

/-- A product of rectilinear morphisms is rectilinear. -/
theorem isRectilinear_pairHom (f : X ⟶ X') (hf : FrFam.Hom.IsRectilinear f) (g : Y ⟶ Y')
    (hg : FrFam.Hom.IsRectilinear g) : FrFam.Hom.IsRectilinear (pairHom h f hf g hg) := fun z => by
  change FrFam.Slot.IsRect (FrFam.Slot.ofOption (Y := pairFam n X' Y')
    (pairIndex f g z) (pairData h f hf g hg z))
  rcases hz : pairIndex f g z with _ | z'
  · exact trivial
  · have he := pairData_eq h hf hg (pairIndex_eq_some hz).1 (pairIndex_eq_some hz).2
    exact (congrArg FrFam.Slot.IsRect
      (FrFam.Slot.ofOption_some_of_eq_some (Y := pairFam n X' Y') he)).mpr
      (isRect_pairPieceEmb h _ _ _ _)

/-- The product of the identities is the identity. -/
theorem pairHom_id (X : FrFam.{w} k) (Y : FrFam.{w} l) (hf : FrFam.Hom.IsRectilinear (𝟙 X))
    (hg : FrFam.Hom.IsRectilinear (𝟙 Y)) : pairHom h (𝟙 X) hf (𝟙 Y) hg = 𝟙 (pairFam n X Y) :=
  Subtype.ext (funext fun z => by
    have hi : pairIndex (𝟙 X) (𝟙 Y) z = some z := by
      unfold pairIndex
      rw [(FrFam.indexFunctor k).map_id, (FrFam.indexFunctor l).map_id]
      exact congrFun (FinPtd.smash.map_id (((FrFam.indexFunctor k).obj X,
        (FrFam.indexFunctor l).obj Y) : FinPtd.{w} × FinPtd.{w})) z
    change FrFam.Slot.ofOption (Y := pairFam n X Y) (pairIndex (𝟙 X) (𝟙 Y) z) _ =
      Sum.inr ⟨z, Emb1.id _⟩
    rw [hi]
    refine FrFam.Slot.ofOption_some_of_eq_some ?_
    obtain ⟨hx, hy⟩ := pairIndex_eq_some hi
    refine (pairData_eq h hf hg hx hy).trans (congrArg some ?_)
    simp only [slotEmb_eq hx rfl, slotEmb_eq hy rfl]
    exact pairPieceEmb_id h _ _)

/-- The product of composites is the composite of the products. -/
theorem pairHom_comp (f : X ⟶ X') (f' : X' ⟶ X'') (hf : FrFam.Hom.IsRectilinear f)
    (hf' : FrFam.Hom.IsRectilinear f') (hff : FrFam.Hom.IsRectilinear (f ≫ f'))
    (g : Y ⟶ Y') (g' : Y' ⟶ Y'') (hg : FrFam.Hom.IsRectilinear g)
    (hg' : FrFam.Hom.IsRectilinear g') (hgg : FrFam.Hom.IsRectilinear (g ≫ g')) :
    pairHom h (f ≫ f') hff (g ≫ g') hgg =
      (pairHom h f hf g hg ≫ pairHom h f' hf' g' hg' : pairFam n X Y ⟶ pairFam n X'' Y'') :=
  Subtype.ext (funext fun z => by
    have hi : pairIndex (f ≫ f') (g ≫ g') z = (pairIndex f g z).bind (pairIndex f' g') := by
      unfold pairIndex
      rw [(FrFam.indexFunctor k).map_comp, (FrFam.indexFunctor l).map_comp]
      exact congrFun (FinPtd.smash.map_comp
        (((FrFam.indexFunctor k).map f, (FrFam.indexFunctor l).map g) :
          ((FrFam.indexFunctor k).obj X, (FrFam.indexFunctor l).obj Y) ⟶
            ((FrFam.indexFunctor k).obj X', (FrFam.indexFunctor l).obj Y'))
        (((FrFam.indexFunctor k).map f', (FrFam.indexFunctor l).map g') :
          ((FrFam.indexFunctor k).obj X', (FrFam.indexFunctor l).obj Y') ⟶
            ((FrFam.indexFunctor k).obj X'', (FrFam.indexFunctor l).obj Y''))) z
    change FrFam.Slot.ofOption (Y := pairFam n X'' Y'') (pairIndex (f ≫ f') (g ≫ g') z) _ =
      FrFam.Slot.comp (Y := pairFam n X' Y') (Z := pairFam n X'' Y'')
        (fun z' => FrFam.Slot.ofOption (pairIndex f' g' z') (pairData h f' hf' g' hg' z'))
        (FrFam.Slot.ofOption (pairIndex f g z) (pairData h f hf g hg z))
    rw [hi]
    refine (FrFam.Slot.comp_ofOption (Y := pairFam n X' Y') (Z := pairFam n X'' Y'') _ _ _ _ _
      (fun z' z'' h₁ h₂ => ?_) (fun z' h₁ _ => pairData_ne_none h hf hg h₁)).symm
    obtain ⟨hx₁, hy₁⟩ := pairIndex_eq_some h₁
    obtain ⟨hx₂, hy₂⟩ := pairIndex_eq_some h₂
    have hs : (f ≫ f').1 (finProdFinEquiv.symm z).1 = Sum.inr ⟨(finProdFinEquiv.symm z'').1,
        (slotEmb _ hx₂).comp (slotEmb _ hx₁)⟩ :=
      ((FrFam.comp_val f f' _).trans (congrArg (FrFam.Slot.comp f'.1) (eq_slotEmb _ hx₁))).trans
        (FrFam.Slot.comp_inr_inr _ _ _ (eq_slotEmb _ hx₂))
    have ht : (g ≫ g').1 (finProdFinEquiv.symm z).2 = Sum.inr ⟨(finProdFinEquiv.symm z'').2,
        (slotEmb _ hy₂).comp (slotEmb _ hy₁)⟩ :=
      ((FrFam.comp_val g g' _).trans (congrArg (FrFam.Slot.comp g'.1) (eq_slotEmb _ hy₁))).trans
        (FrFam.Slot.comp_inr_inr _ _ _ (eq_slotEmb _ hy₂))
    have hx : ((f ≫ f').1 (finProdFinEquiv.symm z).1).index =
        some (finProdFinEquiv.symm z'').1 := by rw [hs]; rfl
    have hy : ((g ≫ g').1 (finProdFinEquiv.symm z).2).index =
        some (finProdFinEquiv.symm z'').2 := by rw [ht]; rfl
    refine Eq.trans ?_ (((congrArg₂
        (fun a b => Option.bind a fun u => Option.map (fun v => Emb1.comp v u) b)
      (pairData_eq h hf hg hx₁ hy₁) (pairData_eq h hf' hg' hx₂ hy₂))).symm)
    refine (pairData_eq h hff hgg hx hy).trans (congrArg some ?_)
    simp only [slotEmb_eq hx hs, slotEmb_eq hy ht]
    exact pairPieceEmb_comp h _ _ _ _ _ _ _ _ _ _)

/-- The product is continuous in the two rectilinear morphisms. -/
theorem continuous_pairHom :
    Continuous fun p : {f : X ⟶ X' // FrFam.Hom.IsRectilinear f} ×
      {g : Y ⟶ Y' // FrFam.Hom.IsRectilinear g} =>
      (pairHom h p.1.1 p.1.2 p.2.1 p.2.2 : pairFam n X Y ⟶ pairFam n X' Y') := by
  refine Continuous.subtype_mk (continuous_pi fun z => ?_) _
  rw [continuous_iff_continuousAt]
  intro p₀
  have hopen : IsOpen {p : {f : X ⟶ X' // FrFam.Hom.IsRectilinear f} ×
      {g : Y ⟶ Y' // FrFam.Hom.IsRectilinear g} |
      FrFam.Hom.index p.1.1 = FrFam.Hom.index p₀.1.1 ∧
        FrFam.Hom.index p.2.1 = FrFam.Hom.index p₀.2.1} :=
    (((FrFam.isLocallyConstant_hom_index X X').isOpen_fiber _).preimage
      (continuous_subtype_val.comp continuous_fst)).inter
      (((FrFam.isLocallyConstant_hom_index Y Y').isOpen_fiber _).preimage
        (continuous_subtype_val.comp continuous_snd))
  refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds ⟨rfl, rfl⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  rcases hz : pairIndex p₀.1.1 p₀.2.1 z with _ | z'
  · refine (continuous_const (y := (Sum.inl PUnit.unit :
      FrFam.Slot ((pairFam n X Y).piece z) (pairFam n X' Y')))).congr fun p => ?_
    have hi : pairIndex p.1.1.1 p.1.2.1 z = none := by
      rw [← hz]
      exact congrArg₂ (fun (α : Fin X.card → Option (Fin X'.card))
          (β : Fin Y.card → Option (Fin Y'.card)) => FinPtd.smash.map ((α, β) :
            ((FrFam.indexFunctor k).obj X, (FrFam.indexFunctor l).obj Y) ⟶
              ((FrFam.indexFunctor k).obj X', (FrFam.indexFunctor l).obj Y')) z) p.2.1 p.2.2
    change _ = FrFam.Slot.ofOption (Y := pairFam n X' Y') (pairIndex p.1.1.1 p.1.2.1 z) _
    rw [hi]
    rfl
  · let S := {p : {f : X ⟶ X' // FrFam.Hom.IsRectilinear f} ×
      {g : Y ⟶ Y' // FrFam.Hom.IsRectilinear g} //
      FrFam.Hom.index p.1.1 = FrFam.Hom.index p₀.1.1 ∧
        FrFam.Hom.index p.2.1 = FrFam.Hom.index p₀.2.1}
    have hx : ∀ p : S, (p.1.1.1.1 (finProdFinEquiv.symm z).1).index =
        some (finProdFinEquiv.symm z').1 :=
      fun p => (congrFun p.2.1 _).trans (pairIndex_eq_some hz).1
    have hy : ∀ p : S, (p.1.2.1.1 (finProdFinEquiv.symm z).2).index =
        some (finProdFinEquiv.symm z').2 :=
      fun p => (congrFun p.2.2 _).trans (pairIndex_eq_some hz).2
    have hex : Continuous fun p : S =>
        (⟨slotEmb _ (hx p), isRect_slotEmb (p.1.1.2 _) (hx p)⟩ :
          {e : Emb1 (X.piece (finProdFinEquiv.symm z).1)
            (X'.piece (finProdFinEquiv.symm z').1) // e.IsRect}) := by
      refine Continuous.subtype_mk ?_ _
      refine ((IsEmbedding.inr (X := PUnit)).comp (IsEmbedding.sigmaMk
        (σ := fun j : Fin X'.card => Emb1 (X.piece (finProdFinEquiv.symm z).1) (X'.piece j))
        (i := (finProdFinEquiv.symm z').1))).isInducing.continuous_iff.2 ?_
      have h₁ : Continuous fun p : S => p.1.1.1 :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      exact ((continuous_apply (finProdFinEquiv.symm z).1).comp
        (continuous_subtype_val.comp h₁)).congr
          fun p => eq_slotEmb _ (hx p)
    have hey : Continuous fun p : S =>
        (⟨slotEmb _ (hy p), isRect_slotEmb (p.1.2.2 _) (hy p)⟩ :
          {e : Emb1 (Y.piece (finProdFinEquiv.symm z).2)
            (Y'.piece (finProdFinEquiv.symm z').2) // e.IsRect}) := by
      refine Continuous.subtype_mk ?_ _
      refine ((IsEmbedding.inr (X := PUnit)).comp (IsEmbedding.sigmaMk
        (σ := fun j : Fin Y'.card => Emb1 (Y.piece (finProdFinEquiv.symm z).2) (Y'.piece j))
        (i := (finProdFinEquiv.symm z').2))).isInducing.continuous_iff.2 ?_
      have h₁ : Continuous fun p : S => p.1.2.1 :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      exact ((continuous_apply (finProdFinEquiv.symm z).2).comp
        (continuous_subtype_val.comp h₁)).congr
          fun p => eq_slotEmb _ (hy p)
    refine (continuous_inr.comp ((continuous_sigmaMk (i := z')).comp
      ((continuous_pairPieceEmb h _ _ _ _).comp (hex.prodMk hey)))).congr fun p => ?_
    have hi : pairIndex p.1.1.1 p.1.2.1 z = some z' := by
      rw [← hz]
      exact congrArg₂ (fun (α : Fin X.card → Option (Fin X'.card))
          (β : Fin Y.card → Option (Fin Y'.card)) => FinPtd.smash.map ((α, β) :
            ((FrFam.indexFunctor k).obj X, (FrFam.indexFunctor l).obj Y) ⟶
              ((FrFam.indexFunctor k).obj X', (FrFam.indexFunctor l).obj Y')) z) p.2.1 p.2.2
    change _ = FrFam.Slot.ofOption (Y := pairFam n X' Y') (pairIndex p.1.1.1 p.1.2.1 z)
      (pairData h p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 z)
    rw [hi]
    exact (FrFam.Slot.ofOption_some_of_eq_some (Y := pairFam n X' Y')
      (pairData_eq h p.1.1.2 p.1.2.2 (hx p) (hy p))).symm

/-! ### The product on simplices -/

section Nerve

open Simplicial SSet

variable {Δ : SimplexCategoryᵒᵖ} (S : (cubeFamilies.{w} k : SSet.{w}).obj Δ)
  (T : (cubeFamilies.{w} l : SSet.{w}).obj Δ)

/-- The product morphisms over a simplex of paths: at every point of the simplex, the product of
the two morphisms of families there. -/
def pairPath {i j : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))} {d : SimplexCategoryᵒᵖ}
    (e : (i ⟶[SSet] j).obj d) :
    C(stdSimplex ℝ (Fin (d.unop.len + 1)),
      pairFam n (S.1.obj i) (T.1.obj i) ⟶ pairFam n (S.1.obj j) (T.1.obj j)) where
  toFun t := pairHom h (FrFam.simplexMap ((S.1.map i j).app d e) t) (S.2 i j d e t)
    (FrFam.simplexMap ((T.1.map i j).app d e) t) (T.2 i j d e t)
  continuous_toFun := (continuous_pairHom h).comp
    (((FrFam.simplexMap ((S.1.map i j).app d e)).continuous.subtype_mk (S.2 i j d e)).prodMk
      ((FrFam.simplexMap ((T.1.map i j).app d e)).continuous.subtype_mk (T.2 i j d e)))

/-- At a point of the simplex the morphism depends only on the two morphisms of families there. -/
theorem pairPath_eq {i j : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))}
    {d : SimplexCategoryᵒᵖ} (e : (i ⟶[SSet] j).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1)))
    {f : S.1.obj i ⟶ S.1.obj j} (hf : FrFam.simplexMap ((S.1.map i j).app d e) t = f)
    {g : T.1.obj i ⟶ T.1.obj j} (hg : FrFam.simplexMap ((T.1.map i j).app d e) t = g)
    (hf' : FrFam.Hom.IsRectilinear f) (hg' : FrFam.Hom.IsRectilinear g) :
    pairPath h S T e t = pairHom h f hf' g hg' := by
  subst hf hg
  rfl

/-- The product morphisms are compatible with the simplicial operators. -/
theorem pairPath_map {i j : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))}
    {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d') (e : (i ⟶[SSet] j).obj d)
    (t : stdSimplex ℝ (Fin (d'.unop.len + 1))) :
    pairPath h S T ((i ⟶[SSet] j).map g e) t = pairPath h S T e (stdSimplex.map g.unop t) := by
  refine (pairPath_eq h S T _ t ?_ ?_ (S.2 i j d e _) (T.2 i j d e _)).trans rfl
  · rw [NatTrans.naturality_apply (S.1.map i j) g e]
    exact FrFam.simplexMap_naturality g _ t
  · rw [NatTrans.naturality_apply (T.1.map i j) g e]
    exact FrFam.simplexMap_naturality g _ t

/-- The product morphisms as a map of simplicial sets of morphisms. -/
def pairMap (i j : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))) :
    (i ⟶[SSet] j) ⟶ SimplicialCategory.sHom (pairFam n (S.1.obj i) (T.1.obj i))
      (pairFam n (S.1.obj j) (T.1.obj j)) where
  app d := ↾fun e => (TopCat.toSSetObjEquiv _ d).symm (pairPath h S T e)
  naturality d d' g := by
    ext e
    exact (TopCat.toSSetObjEquiv _ d').injective
      (ContinuousMap.ext fun t => pairPath_map h S T g e t)

/-- The morphism at a point of a product simplex. -/
theorem simplexMap_pairMap {i j : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))}
    {d : SimplexCategoryᵒᵖ} (e : (i ⟶[SSet] j).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    FrFam.simplexMap ((pairMap h S T i j).app d e) t = pairPath h S T e t :=
  rfl

/-- An enriched functor takes a composite of simplices of paths to the composite of their
images. -/
theorem map_eComp_app {J : Type} [LinearOrder J] {m : ℕ}
    (F : EnrichedFunctor SSet.{0} (SimplicialThickening J) (FrFam.{w} m))
    (i j k : SimplicialThickening J) {d : SimplexCategoryᵒᵖ} (e : (i ⟶[SSet] j).obj d)
    (e' : (j ⟶[SSet] k).obj d) :
    (F.map i k).app d ((eComp SSet.{0} i j k).app d (e, e')) =
      CoherentNerve.sComp ((F.map i j).app d e) ((F.map j k).app d e') :=
  congrArg (fun φ => φ.app d (e, e')) (F.map_comp i j k)

/-- An enriched functor takes an identity of paths to the simplex of the identity. -/
theorem map_eId_app {J : Type} [LinearOrder J] {m : ℕ}
    (F : EnrichedFunctor SSet.{0} (SimplicialThickening J) (FrFam.{w} m))
    (i : SimplicialThickening J) {d : SimplexCategoryᵒᵖ} :
    (F.map i i).app d ((eId SSet.{0} i).app d PUnit.unit) =
      CoherentNerve.sId (F.obj i) d :=
  congrArg (fun φ => φ.app d PUnit.unit) (F.map_id i)

/-- The simplex of the identity is the identity at every point. -/
theorem simplexMap_sId {m : ℕ} (X : FrFam.{w} m) {d : SimplexCategoryᵒᵖ}
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    FrFam.simplexMap (CoherentNerve.sId X d) t = 𝟙 X :=
  rfl

/-- A simplex of a space of morphisms of families is determined by the morphisms at its
points. -/
theorem simplexMap_inj {m : ℕ} {X Y : FrFam.{w} m} {d : SimplexCategoryᵒᵖ}
    {x y : (SimplicialCategory.sHom X Y).obj d}
    (hxy : ∀ t, FrFam.simplexMap x t = FrFam.simplexMap y t) : x = y :=
  (TopCat.toSSetObjEquiv (TopCat.of (X ⟶ Y)) d).injective (ContinuousMap.ext hxy)

/-- The product morphisms over the identity of a vertex are the identity. -/
theorem eId_pairMap (i : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))) :
    eId SSet.{0} i ≫ pairMap h S T i i = eId SSet.{0} (pairFam n (S.1.obj i) (T.1.obj i)) := by
  ext d ⟨⟩
  change (pairMap h S T i i).app d ((eId SSet.{0} i).app d PUnit.unit) =
    CoherentNerve.sId (pairFam n (S.1.obj i) (T.1.obj i)) d
  refine simplexMap_inj (X := pairFam n (S.1.obj i) (T.1.obj i))
    (Y := pairFam n (S.1.obj i) (T.1.obj i)) fun t => ?_
  have hS : FrFam.simplexMap ((S.1.map i i).app d
      ((eId SSet.{0} i).app d PUnit.unit)) t = 𝟙 (S.1.obj i) :=
    (congrArg (fun u => FrFam.simplexMap u t) (map_eId_app S.1 i)).trans (simplexMap_sId _ t)
  have hT : FrFam.simplexMap ((T.1.map i i).app d
      ((eId SSet.{0} i).app d PUnit.unit)) t = 𝟙 (T.1.obj i) :=
    (congrArg (fun u => FrFam.simplexMap u t) (map_eId_app T.1 i)).trans (simplexMap_sId _ t)
  exact ((simplexMap_pairMap h S T _ t).trans (pairPath_eq h S T _ t hS hT
    (hS ▸ S.2 i i d _ t) (hT ▸ T.2 i i d _ t))).trans
    ((pairHom_id h _ _ _ _).trans (simplexMap_sId _ t).symm)

/-- The product morphisms over a composite are the composites of the product morphisms. -/
theorem eComp_pairMap (i j m : SimplicialThickening (ULift (Fin (Δ.unop.len + 1)))) :
    eComp SSet.{0} i j m ≫ pairMap h S T i m =
      (pairMap h S T i j ⊗ₘ pairMap h S T j m) ≫ eComp SSet.{0} (pairFam n (S.1.obj i) (T.1.obj i))
        (pairFam n (S.1.obj j) (T.1.obj j)) (pairFam n (S.1.obj m) (T.1.obj m)) := by
  ext d ⟨e, e'⟩
  change (pairMap h S T i m).app d ((eComp SSet.{0} i j m).app d (e, e')) =
    CoherentNerve.sComp ((pairMap h S T i j).app d e) ((pairMap h S T j m).app d e')
  refine simplexMap_inj (X := pairFam n (S.1.obj i) (T.1.obj i))
    (Y := pairFam n (S.1.obj m) (T.1.obj m)) fun t => ?_
  refine Eq.trans ?_ (FrFam.simplexMap_sComp (Y := pairFam n (S.1.obj j) (T.1.obj j)) _ _ t).symm
  exact (pairPath_eq h S T _ t
    ((congrArg (fun u => FrFam.simplexMap u t) (map_eComp_app S.1 i j m e e')).trans
      (FrFam.simplexMap_sComp _ _ t))
    ((congrArg (fun u => FrFam.simplexMap u t) (map_eComp_app T.1 i j m e e')).trans
      (FrFam.simplexMap_sComp _ _ t))
    ((S.2 i j d e t).comp (S.2 j m d e' t)) ((T.2 i j d e t).comp (T.2 j m d e' t))).trans
    (pairHom_comp h _ _ (S.2 i j d e t) (S.2 j m d e' t) _ _ _ (T.2 i j d e t)
      (T.2 j m d e' t) _)

/-- The product of two simplices of families of unions of cubes. -/
def pairSimplex :
    EnrichedFunctor SSet.{0} (SimplicialThickening (ULift (Fin (Δ.unop.len + 1))))
      (FrFam.{w} n) where
  obj i := pairFam n (S.1.obj i) (T.1.obj i)
  map i j := pairMap h S T i j
  map_id := eId_pairMap h S T
  map_comp := eComp_pairMap h S T

/-- The product simplex is one of families of unions of cubes. -/
theorem pairSimplex_mem :
    (pairSimplex h S T : (FrOp.{w} n).obj Δ) ∈ (cubeFamilies.{w} n).obj Δ :=
  fun i j d e t => isRectilinear_pairHom h _ (S.2 i j d e t) _ (T.2 i j d e t)

end Nerve

end CubePairs

open CubePairs

/-- The product of little cubes `ρ` of Dunn additivity on symmetric monoidal envelopes: for
`k + l = n`, the map of two variables from the families of unions of `k`-cubes and of `l`-cubes
to those of `n`-cubes.  Families with `a` and `b` members go to the family with a member for each
pair, numbered lexicographically, whose cubes are the pairs of cubes of the two; two morphisms go
to the smash product of their maps of pointed sets with the products of the embeddings,
`(t, y) ↦ (σ t, ρ y)` on each pair of cubes, the first `k` coordinates being those of the first
factor.

See more: lurie-ha p.768
Convention: Construction 5.1.2.1 on envelopes, where members are unions of cubes instead of single ones, on which it is the source's functor; coordinates of the first factor first, pairs numbered lexicographically; k + l = n is given as a hypothesis. -/
def cubesProduct (h : k + l = n) :
    (cubeFamilies.{w} k : SSet.{w}) ⊗ (cubeFamilies.{w} l : SSet.{w}) ⟶
      (cubeFamilies.{w} n : SSet.{w}) where
  app Δ := ↾fun p => ⟨pairSimplex h p.1 p.2, pairSimplex_mem h p.1 p.2⟩
  naturality Δ Δ' g := by
    ext p
    refine Subtype.ext (EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_)
    ext d e
    rfl

end FurtherTheory
