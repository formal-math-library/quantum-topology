/-
Local moves between towers of complexes of planar words.
-/
import Canon.FoamCategories.Kirby.LocalMove.TangleHomotopy
import Canon.Lemmas.FoamCategories.Kirby.AssociatorUnique
import Canon.Lemmas.FoamCategories.Kirby.StrandDot

/-!
# Local moves of towers

Bar-Natan's complexes of tangles form a planar algebra, so a map between the complexes of a
small piece of a diagram gives one between those of the whole diagram: it is stacked with
identities.  Here the diagram is a tower of stages and the piece a block of consecutive stages, or
one stage with a dot.  In a planar algebra the two ways of stacking three diagrams give the same
diagram, so the stacks of stages are rebracketed by the associativity isomorphism, the only one that
is natural in its three factors and made of isotopies.

## Main definitions

* `FoamCat.IsDotMap`: the map of a dot on one strand at one stage.
* `FoamCat.IsLocalMove`: the map of a tower made from a map of a block of stages.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable (k : Type) [CommRing k]

/-- A tower with `b` strands above, as an object of the homotopy category. -/
def towerObj (n : ℕ) {b : ℕ} (S : List TowerStage) (h : towerAfter n S = b) :
    TangleHomotopyCategory k (n + b) :=
  (tangleClass k (n + b)).obj (castTop h (towerComplex k n S)).1

variable {k}

/-- A map of one stage, extended by identities on the stages above it. -/
def stageBelowHom {n : ℕ} {x x' : TowerStage} (h : towerAfter n [x'] = towerAfter n [x])
    (g : (towerComplex k n [x]).1 ⟶ (castTop h (towerComplex k n [x'])).1) :
    ∀ (post : List TowerStage) (p : towerAfter n (x' :: post) = towerAfter n (x :: post)),
      (towerComplex k n (x :: post)).1 ⟶ (castTop p (towerComplex k n (x' :: post))).1
  | [], _ => g
  | w :: R, _ => stackBelowHom (c := fun b => towerAfter b (w :: R))
      (fun b => towerComplex k b (w :: R)) h g

/-- Equal towers give equal objects. -/
theorem towerObj_congr {n b : ℕ} {S S' : List TowerStage} (e : S = S') (h : towerAfter n S = b)
    (h' : towerAfter n S' = b) : towerObj k n S h = towerObj k n S' h' := by
  subst e
  rfl

/-- A map of complexes renamed along equalities of their numbers of points above. -/
def castTopMap {n b b₁ b₂ : ℕ} (h₁ : b₁ = b) (h₂ : b₂ = b) (p : b₂ = b₁)
    {X : TangleKom k (n + b₁)} {X' : TangleKom k (n + b₂)} (f : X.1 ⟶ (castTop p X').1) :
    (castTop h₁ X).1 ⟶ (castTop h₂ X').1 := by
  subst h₁ h₂
  exact f

/-- **The map of a dot on a strand**: the towers `S` and `S'` differ only in the stage number
`pos`, of straight strands, whose quantum shift grows by `2`, and the map of their complexes is
the identity cobordism of that stage with one dot on the curtain over the strand `p`, stacked with
the identities of the other stages.

See more: bar-natan-tangles-cobordisms p.51
See more: bar-natan-tangles-cobordisms p.24
See more: bar-natan-tangles-cobordisms p.23
Convention: only a dot on a vertical curtain is meant; it is a marking of degree `-2` for the degree `χ - |B| / 2`, so it goes from the shift `q` to `q + 2`, and twice a dot is a handle. -/
def IsDotMap {n b : ℕ} (p pos : ℕ) (S S' : List TowerStage) (hS : towerAfter n S = b)
    (hS' : towerAfter n S' = b) (f : towerObj k n S hS ⟶ towerObj k n S' hS') : Prop :=
  ∃ (pre post : List TowerStage) (a q : ℤ) (hp : p < towerAfter n pre)
    (eS : S = pre ++ (a, q, []) :: post) (eS' : S' = pre ++ (a, q + 2, []) :: post)
    (h : towerAfter (towerAfter n pre) ((a, q + 2, []) :: post) =
      towerAfter (towerAfter n pre) ((a, q, []) :: post))
    (h' : towerAfter n (pre ++ (a, q + 2, []) :: post) =
      towerAfter n (pre ++ (a, q, []) :: post)),
    pre.length = pos ∧
      f = eqToHom (towerObj_congr eS hS (eS ▸ hS)) ≫
        (tangleClass k _).map (castTopMap (eS ▸ hS) (eS' ▸ hS') h'
          (whiskerBelow pre (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h h' (stageBelowHom (x := (a, q, [])) (x' := (a, q + 2, [])) rfl
            (oneSummandHom a (strandDot k _ ⟨p, hp⟩ q)) post h))) ≫
        eqToHom (towerObj_congr eS'.symm (eS' ▸ hS') hS')

variable (k) in
/-- Stacks are rebracketed in one way only that is natural and made of isotopies. -/
theorem existsUnique_rebracketing : ∃! α : StackRebracketing k, α.IsNatural ∧ α.IsPlanar := by
  refine ⟨fun a b c d P Q R => (stackComplexAssocIso (Or.inl rfl) P.2 Q.2 R.2).symm, ⟨?_, ?_⟩, ?_⟩
  · intro a b c d P P' Q Q' R R' f g h
    exact inv_square _ _ (stackComplexAssocIso_naturality f g h)
  · intro a b c d P Q R i z w
    exact stackComplexAssocIso_inv_isotopic (Or.inl rfl) P.2 Q.2 R.2 i z w
  · intro α hα
    funext a b c d P Q R
    exact eq_stackComplexAssocIso_symm hα.1 hα.2 P Q R

variable (k) in
/-- The associativity isomorphisms of stacking: the only ones that are natural and made of
isotopies. -/
def stackAssociator : StackRebracketing k :=
  (existsUnique_rebracketing k).choose

/-- The stages `post` put on top of a complex. -/
def putOnTop {n b : ℕ} (X : TangleKom k (n + b)) (post : List TowerStage) :
    TangleKom k (n + towerAfter b post) :=
  match post with
  | [] => X
  | w :: R => (towerComplex k b (w :: R)).stack X

/-- Stages on top of the upper one of two complexes are on top of both. -/
def putOnTopStack {a b c : ℕ} (Z : TangleKom k (b + c)) (Y : TangleKom k (a + b))
    (post : List TowerStage) : ((putOnTop Z post).stack Y).1 ≅ (putOnTop (Z.stack Y) post).1 :=
  match post with
  | [] => Iso.refl _
  | _ :: _ => stackAssociator k ..

/-- A complex put below two isomorphic ones, of which one is renamed. -/
def stackOnIso {a b c c' : ℕ} (h : c' = c) {X : TangleKom k (b + c)} {X' : TangleKom k (b + c')}
    (Y : TangleKom k (a + b)) {W : TangleKom k (a + c')} (e : X.1 ≅ (castTop h X').1)
    (e' : (X'.stack Y).1 ≅ W.1) : (X.stack Y).1 ≅ (castTop h W).1 := by
  subst h
  exact ⟨stackHom e.hom (𝟙 _), stackHom e.inv (𝟙 _),
    by rw [stackHom_comp, e.hom_inv_id, Category.comp_id, stackHom_id],
    by rw [stackHom_comp, e.inv_hom_id, Category.comp_id, stackHom_id]⟩ ≪≫ e'

/-- The stages of a tower from some place on put on top of the lower ones. -/
def towerSplit (post : List TowerStage) {n : ℕ} (s : TowerStage) (B : List TowerStage)
    (h : towerAfter (towerAfter n (s :: B)) post = towerAfter n (s :: B ++ post)) :
    (towerComplex k n (s :: B ++ post)).1 ≅
      (castTop h (putOnTop (towerComplex k n (s :: B)) post)).1 := by
  induction B generalizing n s with
  | nil => cases post <;> exact Iso.refl _
  | cons t B ih => exact stackOnIso h (towerComplex k n [s]) (ih t h) (putOnTopStack _ _ post)

/-- A map of complexes with the same stages put on top of both. -/
def putOnTopHom {n b b' : ℕ} (q : b' = b) {X : TangleKom k (n + b)} {X' : TangleKom k (n + b')}
    (Ψ : X.1 ⟶ (castTop q X').1) (post : List TowerStage) : (putOnTop X post).1 ⟶
      (castTop (congrArg (fun b => towerAfter b post) q) (putOnTop X' post)).1 := by
  subst q
  exact match post with
  | [] => Ψ
  | _ :: _ => stackHom (𝟙 _) Ψ

/-- **A local move** `D(I, …, Ψ, …, I)` of towers: the towers `S` and `S'` have the stages `pre`
below and `post` above in common, `Ψ` is a chain map between the complexes of the stages in
between, one or more, and `f` is the class of `Ψ` stacked with the identities of the others.

See more: bar-natan-tangles-cobordisms p.24
See more: bar-natan-tangles-cobordisms p.23
See more: bar-natan-tangles-cobordisms p.51
Convention: p.24's `D(I, …, Ψ, …, I)` up to homotopy, `D` the planar arc diagram of boxes one above another, in the dotted `Kob` of p.51; brackets are moved by the associativity isomorphism of stacking, the only natural one that consists of isotopies. -/
def IsLocalMove {n b : ℕ} (pre post : List TowerStage) {s s' : TowerStage} {B B' : List TowerStage}
    {q : towerAfter (towerAfter n pre) (s' :: B') = towerAfter (towerAfter n pre) (s :: B)}
    (Ψ : (towerComplex k (towerAfter n pre) (s :: B)).1 ⟶
      (castTop q (towerComplex k (towerAfter n pre) (s' :: B'))).1)
    {S S' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    (f : towerObj k n S hS ⟶ towerObj k n S' hS') : Prop :=
  ∃ (e : S = pre ++ (s :: B ++ post)) (e' : S' = pre ++ (s' :: B' ++ post))
    (h : towerAfter (towerAfter n pre) (s' :: B' ++ post) =
      towerAfter (towerAfter n pre) (s :: B ++ post))
    (h' : towerAfter n (pre ++ (s' :: B' ++ post)) = towerAfter n (pre ++ (s :: B ++ post))),
    f = eqToHom (towerObj_congr e hS (e ▸ hS)) ≫
      (tangleClass k _).map (castTopMap (e ▸ hS) (e' ▸ hS') h'
        (whiskerBelow pre (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) h h'
          (transportHom (towerAfter_append _ (s :: B) post).symm
            (towerAfter_append _ (s' :: B') post).symm _ h (towerSplit post s B _)
            (towerSplit post s' B' _) (putOnTopHom q Ψ post)))) ≫
      eqToHom (towerObj_congr e'.symm (e' ▸ hS') hS')

end FoamCat

end
