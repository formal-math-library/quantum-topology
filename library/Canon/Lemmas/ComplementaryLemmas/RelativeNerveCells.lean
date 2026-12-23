/-
The cells of a functor between relative nerves.
-/
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The cells of a functor between relative nerves

Let `F` and `G` be diagrams of simplicial sets on a category `I`. A value of `F` at the first object
of a chain of morphisms can be pushed along the chain, which gives a map into the relative nerve of
`F`. A functor from the relative nerve of `F` to that of `G` over the nerve of `I` thus gives, for
each chain `i₀ ⟶ ⋯ ⟶ iₖ`, a map from `F i₀ × Δ[k]` to `G iₖ`: its *cell* over the chain. Over an
object the cell is the functor `F i ⟶ G i` between the values, and over a morphism `f : i ⟶ j` it is
a natural transformation from `G f ∘ h i` to `h j ∘ F f`.

## Main definitions

* `ComplementaryLemmas.chainPush`: pushing a value along a chain.
* `ComplementaryLemmas.chainCell`: the cell of a functor of relative nerves over a chain.
* `ComplementaryLemmas.chainCell_restrict`: the faces and degeneracies of cells.
* `ComplementaryLemmas.chainCell_vertex`: the cell at a vertex.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open Export (relativeNerve RelativeNerveSimplex)
open InfinityCat.Monadicity

namespace ComplementaryLemmas

noncomputable section

variable {I : Type u} [SmallCategory I] (F : I ⥤ SSet.{u}) {G : I ⥤ SSet.{u}}

/-- The arrows of a chain compose. -/
theorem chain_map_trans {k : ℕ} (c : ComposableArrows I k) {i j l : Fin (k + 1)} (u : i ≤ j)
    (v : j ≤ l) :
    c.map (homOfLE u) ≫ 𝟙 _ ≫ c.map (homOfLE v) = c.map (homOfLE (u.trans v)) := by
  rw [Category.id_comp, ← Functor.map_comp]
  rfl

/-- The family that pushes the values at the first object of a chain along the chain. -/
def chainFamily {k : ℕ} (c : ComposableArrows I k) :
    Family (snd (F.obj (c.obj 0)) Δ[k] ≫ SSet.yonedaEquiv.symm c) F where
  val l a := (F.map (c.map (homOfLE (Fin.zero_le
    ((SSet.stdSimplex.objEquiv a.2).toOrderHom (Fin.last l.len)))))).app (op l) a.1
  compat {l l'} ψ a := by
    refine (map_map_apply F _ _ _).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (F.map _) ψ.op a.1)
    refine congrArg (fun g => (F.map g).app (op l') ((F.obj (c.obj 0)).map ψ.op a.1)) ?_
    exact chain_map_trans c (Fin.zero_le _)
      ((SSet.stdSimplex.objEquiv a.2).toOrderHom.monotone (Fin.le_last _))

/-- Pushing the value at the first object of a chain along the chain, as a map into the relative
nerve. -/
def chainPush {k : ℕ} (c : ComposableArrows I k) : F.obj (c.obj 0) ⊗ Δ[k] ⟶ relativeNerve F :=
  (chainFamily F c).toHom

variable {F}

/-- The *cell* over a chain `c` of a functor `h` of relative nerves over the nerve of the index
category: a value at the first object of `c` is pushed along `c`, and its image under `h` is read in
the value at the last object of `c`. -/
def chainCell {h : relativeNerve F ⟶ relativeNerve G}
    (hh : h ≫ Export.relativeNerve.proj G = Export.relativeNerve.proj F) {k : ℕ}
    (c : ComposableArrows I k) : F.obj (c.obj 0) ⊗ Δ[k] ⟶ G.obj (c.obj (Fin.last k)) :=
  pushLast (SSet.yonedaEquiv.symm c) (snd _ _) (chainPush F c ≫ h) (by
    rw [Category.assoc, hh]
    rfl)

/-- The morphism to the last object, restricted along an operator. -/
theorem toLast_restrict {n m : SimplexCategory} (b : stdSimplex.obj n ⟶ nerve I) (ψ : m ⟶ n)
    {k : SimplexCategory} (t : (stdSimplex.{u}.obj m).obj (op k)) :
    toLast b ((stdSimplex.map ψ).app (op k) t) = toLast (stdSimplex.map ψ ≫ b) t ≫
      toLast b ((stdSimplex.map ψ).app (op m) (topSimplex m)) := by
  obtain ⟨f, rfl⟩ : ∃ f : k ⟶ m, (stdSimplex.{u}.obj m).map f.op (topSimplex m) = t :=
    ⟨_, eq_map_topSimplex t⟩
  rw [toLast_eq (stdSimplex.map ψ ≫ b) _ f rfl, eqToHom_refl, Category.id_comp]
  exact (lastTransition_toLast b f ((stdSimplex.map ψ).app (op m) (topSimplex m))).symm

/-- Pushing to the last value, restricted along an operator. -/
theorem pushLast_restrict {n m : SimplexCategory} (b : stdSimplex.obj n ⟶ nerve I) (ψ : m ⟶ n)
    {A : SSet.{u}} (g : A ⟶ stdSimplex.obj m) (σ : A ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = (g ≫ stdSimplex.map ψ) ≫ b) :
    pushLast b (g ≫ stdSimplex.map ψ) σ h = pushLast (stdSimplex.map ψ ≫ b) g σ
      (h.trans (Category.assoc _ _ _)) ≫
        F.map (toLast b ((stdSimplex.map ψ).app (op m) (topSimplex m))) := by
  ext k a
  refine Eq.trans ?_ (map_map_apply F _ _ _).symm
  exact congrArg (fun f => (F.map f).app k ((Family.ofHom σ h).val k.unop a))
    (toLast_restrict b ψ (g.app k a))

/-- The chain that an operator picks from a chain. -/
abbrev subchain {k l : ℕ} (c : ComposableArrows I k) (ψ : ⦋l⦌ ⟶ ⦋k⦌) : ComposableArrows I l :=
  c.whiskerLeft ψ.toOrderHom.monotone.functor

variable (F) in
/-- Pushing a value along a chain, restricted along an operator. -/
theorem chainPush_restrict {k l : ℕ} (c : ComposableArrows I k) (ψ : ⦋l⦌ ⟶ ⦋k⦌) :
    F.obj (c.obj 0) ◁ stdSimplex.map ψ ≫ chainPush F c =
      F.map (c.map (homOfLE (Fin.zero_le (ψ.toOrderHom 0)))) ▷ Δ[l] ≫
        chainPush F (subchain c ψ) := by
  refine hom_ext (b := snd _ _ ≫ stdSimplex.map ψ ≫ SSet.yonedaEquiv.symm c) rfl rfl fun m a => ?_
  have e₁ : (Family.ofHom (F.obj (c.obj 0) ◁ stdSimplex.map ψ ≫ chainPush F c)
      (b := snd _ _ ≫ stdSimplex.map ψ ≫ SSet.yonedaEquiv.symm c) rfl).val m a =
        (chainFamily F c).val m ((F.obj (c.obj 0) ◁ stdSimplex.map ψ).app (op m) a) :=
    congrArg (fun φ => Family.val φ m ((F.obj (c.obj 0) ◁ stdSimplex.map ψ).app (op m) a))
      (chainFamily F c).ofHom_toHom
  have e₂ : (Family.ofHom (F.map (c.map (homOfLE (Fin.zero_le (ψ.toOrderHom 0)))) ▷ Δ[l] ≫
      chainPush F (subchain c ψ))
      (b := snd _ _ ≫ stdSimplex.map ψ ≫ SSet.yonedaEquiv.symm c) rfl).val m a =
        (chainFamily F (subchain c ψ)).val m
          ((F.map (c.map (homOfLE (Fin.zero_le (ψ.toOrderHom 0)))) ▷ Δ[l]).app (op m) a) :=
    congrArg (fun φ => Family.val φ m
      ((F.map (c.map (homOfLE (Fin.zero_le (ψ.toOrderHom 0)))) ▷ Δ[l]).app (op m) a))
      (chainFamily F (subchain c ψ)).ofHom_toHom
  rw [e₁, e₂]
  refine Eq.trans ?_ (map_map_apply F _ _ _).symm
  exact congrArg (fun f => (F.map f).app (op m) a.1) (c.map_comp _ _)

/-- **Restriction of cells.** The cell over a chain, restricted along an operator, is the cell over
the subchain with the transports before and after it. -/
theorem chainCell_restrict {h : relativeNerve F ⟶ relativeNerve G}
    (hh : h ≫ Export.relativeNerve.proj G = Export.relativeNerve.proj F) {k l : ℕ}
    (c : ComposableArrows I k) (ψ : ⦋l⦌ ⟶ ⦋k⦌) :
    F.obj (c.obj 0) ◁ stdSimplex.map ψ ≫ chainCell hh c =
      F.map (c.map (homOfLE (Fin.zero_le (ψ.toOrderHom 0)))) ▷ Δ[l] ≫ chainCell hh (subchain c ψ) ≫
        G.map (c.map (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last l))))) := by
  have e := pushLast_restrict (SSet.yonedaEquiv.symm c) ψ (snd (F.obj (c.obj 0)) Δ[l])
    ((F.obj (c.obj 0) ◁ stdSimplex.map ψ ≫ chainPush F c) ≫ h) (by
      rw [Category.assoc, hh]
      rfl)
  have e' : toLast (SSet.yonedaEquiv.symm c) ((stdSimplex.map ψ).app (op ⦋l⦌) (topSimplex ⦋l⦌)) =
      c.map (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last l)))) :=
    (toLast_eq (SSet.yonedaEquiv.symm c) _ ψ rfl).trans
      ((Category.id_comp _).trans (Category.id_comp _))
  have key : ∀ (σ σ' : F.obj (c.obj 0) ⊗ Δ[l] ⟶ relativeNerve G) (_ : σ = σ')
      (w : σ ≫ Export.relativeNerve.proj G = snd _ _ ≫ stdSimplex.map ψ ≫ SSet.yonedaEquiv.symm c)
      (w' : σ' ≫ Export.relativeNerve.proj G =
        snd _ _ ≫ stdSimplex.map ψ ≫ SSet.yonedaEquiv.symm c),
      pushLast (stdSimplex.map ψ ≫ SSet.yonedaEquiv.symm c) (snd _ _) σ w =
        pushLast (stdSimplex.map ψ ≫ SSet.yonedaEquiv.symm c) (snd _ _) σ' w' := by
    rintro σ _ rfl w w'
    rfl
  have w : (F.map (c.map (homOfLE (Fin.zero_le (ψ.toOrderHom 0)))) ▷ Δ[l] ≫
      chainPush F (subchain c ψ) ≫ h) ≫ Export.relativeNerve.proj G =
        snd _ _ ≫ stdSimplex.map ψ ≫ SSet.yonedaEquiv.symm c :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) hh)))
  refine Eq.trans ?_ (e.trans ?_)
  · rfl
  · exact congrArg₂ (· ≫ ·) (key _ _ ((congrArg (· ≫ h) (chainPush_restrict F c ψ)).trans
      (Category.assoc _ _ _)) _ w) (congrArg G.map e')

/-- The restriction of a cell along an operator, in terms of a chain that is equal to the
subchain. -/
theorem chainCell_face {h : relativeNerve F ⟶ relativeNerve G}
    (hh : h ≫ Export.relativeNerve.proj G = Export.relativeNerve.proj F) {k l : ℕ}
    (c : ComposableArrows I k) (ψ : ⦋l⦌ ⟶ ⦋k⦌) (c' : ComposableArrows I l) (e : subchain c ψ = c')
    (f : c.obj 0 ⟶ c'.obj 0) (g : c'.obj (Fin.last l) ⟶ c.obj (Fin.last k))
    (hf : c.map (homOfLE (Fin.zero_le (ψ.toOrderHom 0))) ≫ eqToHom (Functor.congr_obj e 0) = f)
    (hg : eqToHom (Functor.congr_obj e (Fin.last l)).symm ≫
      c.map (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last l)))) = g) :
    F.obj (c.obj 0) ◁ SSet.stdSimplex.map ψ ≫ chainCell hh c =
      F.map f ▷ Δ[l] ≫ chainCell hh c' ≫ G.map g := by
  subst e hf hg
  refine (chainCell_restrict hh c ψ).trans ?_
  exact congrArg₂ (fun a b => F.map a ▷ Δ[l] ≫ chainCell hh (subchain c ψ) ≫ G.map b)
    (Category.comp_id _).symm (Category.id_comp _).symm

/-- The map `X ⟶ X ⊗ Δ[k]` at the vertex `i`. -/
abbrev atVertex (X : SSet.{u}) {k : ℕ} (i : Fin (k + 1)) : X ⟶ X ⊗ Δ[k] :=
  lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))

/-- The map at a vertex is natural. -/
@[reassoc]
theorem atVertex_whiskerRight {X Y : SSet.{u}} (f : X ⟶ Y) {k : ℕ} (i : Fin (k + 1)) :
    atVertex X i ≫ f ▷ Δ[k] = f ≫ atVertex Y i :=
  rfl

/-- The map at a vertex followed by an operator. -/
@[reassoc]
theorem atVertex_whiskerLeft (X : SSet.{u}) {k l : ℕ} (i : Fin (l + 1)) (ψ : ⦋l⦌ ⟶ ⦋k⦌) :
    atVertex X i ≫ X ◁ SSet.stdSimplex.map ψ = atVertex X (ψ.toOrderHom i) := by
  rw [lift_whiskerLeft]
  congr 1

/-- The cell over a chain at a vertex `i`. -/
theorem atVertex_chainCell {h : relativeNerve F ⟶ relativeNerve G}
    (hh : h ≫ Export.relativeNerve.proj G = Export.relativeNerve.proj F) {k : ℕ}
    (c : ComposableArrows I k) (i : Fin (k + 1)) :
    atVertex _ i ≫ chainCell hh c = F.map (c.map (homOfLE (Fin.zero_le i))) ≫
      (atVertex _ 0 ≫ chainCell hh (subchain c (SimplexCategory.const ⦋0⦌ ⦋k⦌ i))) ≫
        G.map (c.map (homOfLE (Fin.le_last i))) := by
  have e := chainCell_restrict hh c (SimplexCategory.const ⦋0⦌ ⦋k⦌ i)
  have e' := atVertex_whiskerLeft (F.obj (c.obj 0)) 0 (SimplexCategory.const ⦋0⦌ ⦋k⦌ i)
  refine (congrArg (· ≫ chainCell hh c) e'.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) e).trans ?_))
  exact (atVertex_whiskerRight_assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)

/-- The simplex of the relative nerve that a vertex gives over a chain. -/
def pushVertex {k : ℕ} (c : ComposableArrows I k) (x : (F.obj (c.obj 0)) _⦋0⦌) :
    RelativeNerveSimplex F ⦋k⦌ :=
  SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[k]) ≫ chainPush F c)

/-- The morphism to the last object at the top simplex is the identity. -/
theorem toLast_topSimplex {n : SimplexCategory} (b : SSet.stdSimplex.obj n ⟶ nerve I) :
    toLast b (topSimplex n) = 𝟙 _ := by
  have h : topSimplex n = (SSet.stdSimplex.{u}.obj n).map (𝟙 n : n ⟶ n).op (topSimplex n) :=
    ((SSet.stdSimplex.{u}.obj n).map_id_apply (op n) (topSimplex n)).symm
  have h' : (chainAt b (topSimplex n)).map (homOfLE (Fin.le_last ((𝟙 n : n ⟶ n).toOrderHom
      (Fin.last n.len)))) = 𝟙 _ := (chainAt b (topSimplex n)).map_id _
  rw [toLast_eq b _ (𝟙 n) h, lastTransition]
  refine (congrArg (eqToHom _ ≫ ·) (congrArg (eqToHom _ ≫ ·) h')).trans ?_
  refine (congrArg (eqToHom _ ≫ ·) (Category.comp_id _)).trans ?_
  exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

/-- The cell over a chain at a vertex is the last value of the image of the simplex that the vertex
gives. -/
theorem chainCell_vertex {h : relativeNerve F ⟶ relativeNerve G}
    (hh : h ≫ Export.relativeNerve.proj G = Export.relativeNerve.proj F) {k : ℕ}
    (c : ComposableArrows I k) (x : (F.obj (c.obj 0)) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[k]) ≫ chainCell hh c) =
      lastValue (show RelativeNerveSimplex G ⦋k⦌ from h.app (op ⦋k⦌) (pushVertex c x))
        (i := c.obj (Fin.last k)) (congrArg (fun c : ComposableArrows I k => c.obj (Fin.last k))
          (congrArg (fun f => f.app (op ⦋k⦌) (pushVertex c x)) hh)) :=
  (congrArg (fun g => (G.map g).app (op ⦋k⦌) _)
    (toLast_topSimplex (SSet.yonedaEquiv.symm c))).trans (by rw [G.map_id]; rfl)

/-- The cells of the map of a natural transformation `α` are given by `α` and the transports. -/
theorem chainCell_nerveMapNat (α : F ⟶ G) {k : ℕ} (c : ComposableArrows I k) :
    chainCell (nerveMapNat_proj α) c =
      fst _ _ ≫ F.map (c.map (homOfLE (Fin.zero_le (Fin.last k)))) ≫ α.app _ := by
  ext ⟨m⟩ ⟨x, t⟩
  obtain ⟨f, rfl⟩ : ∃ f : m ⟶ ⦋k⦌, (SSet.stdSimplex.{u}.obj ⦋k⦌).map f.op (topSimplex ⦋k⦌) = t :=
    ⟨_, eq_map_topSimplex t⟩
  have e : toLast (SSet.yonedaEquiv.symm c)
      ((SSet.stdSimplex.{u}.obj ⦋k⦌).map f.op (topSimplex ⦋k⦌)) =
      c.map (homOfLE (Fin.le_last (f.toOrderHom (Fin.last m.len)))) :=
    (toLast_eq (SSet.yonedaEquiv.symm c) _ f rfl).trans
      ((Category.id_comp _).trans (Category.id_comp _))
  let a : (F.obj (c.obj 0) ⊗ Δ[k]).obj (op m) :=
    (x, (SSet.stdSimplex.{u}.obj ⦋k⦌).map f.op (topSimplex ⦋k⦌))
  have h₁ : (Family.ofHom (chainPush F c ≫ nerveMapNat α)
      (b := snd _ _ ≫ SSet.yonedaEquiv.symm c) rfl).val m a =
        (α.app _).app (op m) ((chainFamily F c).val m a) :=
    (Family.ofHom_nerveMapNat α (chainPush F c) rfl m a).trans
      (congrArg (fun φ => (α.app _).app (op m) (Family.val φ m a)) (chainFamily F c).ofHom_toHom)
  refine (congrArg₂ (fun g y => (G.map g).app (op m) y) e h₁).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) (op m)) _).symm.trans ?_
  refine congrArg ((α.app _).app (op m)) ((map_map_apply F _ _ _).trans ?_)
  exact congrArg (fun g => (F.map g).app (op m) x) (c.map_comp _ _).symm

/-- Pushing a value along a chain is natural. -/
theorem chainPush_nerveMapNat (α : F ⟶ G) {k : ℕ} (c : ComposableArrows I k) :
    chainPush F c ≫ nerveMapNat α = α.app (c.obj 0) ▷ Δ[k] ≫ chainPush G c := by
  refine hom_ext (b := snd _ _ ≫ SSet.yonedaEquiv.symm c) rfl rfl fun m a => ?_
  have e₁ : (Family.ofHom (chainPush F c ≫ nerveMapNat α)
      (b := snd _ _ ≫ SSet.yonedaEquiv.symm c) rfl).val m a =
        (α.app _).app (op m) ((chainFamily F c).val m a) :=
    (Family.ofHom_nerveMapNat α (chainPush F c) rfl m a).trans
      (congrArg (fun φ => (α.app _).app (op m) (Family.val φ m a)) (chainFamily F c).ofHom_toHom)
  have e₂ : (Family.ofHom (α.app (c.obj 0) ▷ Δ[k] ≫ chainPush G c)
      (b := snd _ _ ≫ SSet.yonedaEquiv.symm c) rfl).val m a =
        (chainFamily G c).val m ((α.app (c.obj 0) ▷ Δ[k]).app (op m) a) :=
    congrArg (fun φ => Family.val φ m ((α.app (c.obj 0) ▷ Δ[k]).app (op m) a))
      (chainFamily G c).ofHom_toHom
  rw [e₁, e₂]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality _) (op m)) a.1

/-- The cells of a functor after the map of a natural transformation. -/
theorem chainCell_comp {H : I ⥤ SSet.{u}} (α : F ⟶ G) {h : relativeNerve G ⟶ relativeNerve H}
    (hh : h ≫ Export.relativeNerve.proj H = Export.relativeNerve.proj G)
    {h' : relativeNerve F ⟶ relativeNerve H}
    (hh' : h' ≫ Export.relativeNerve.proj H = Export.relativeNerve.proj F)
    (e : nerveMapNat α ≫ h = h') {k : ℕ} (c : ComposableArrows I k) :
    chainCell hh' c = α.app (c.obj 0) ▷ Δ[k] ≫ chainCell hh c := by
  subst e
  have key : ∀ (σ σ' : F.obj (c.obj 0) ⊗ Δ[k] ⟶ relativeNerve H) (_ : σ = σ')
      (w : σ ≫ Export.relativeNerve.proj H = snd _ _ ≫ SSet.yonedaEquiv.symm c)
      (w' : σ' ≫ Export.relativeNerve.proj H = snd _ _ ≫ SSet.yonedaEquiv.symm c),
      pushLast (SSet.yonedaEquiv.symm c) (snd _ _) σ w =
        pushLast (SSet.yonedaEquiv.symm c) (snd _ _) σ' w' := by
    rintro σ _ rfl w w'
    rfl
  have w : (α.app (c.obj 0) ▷ Δ[k] ≫ chainPush G c ≫ h) ≫ Export.relativeNerve.proj H =
      snd _ _ ≫ SSet.yonedaEquiv.symm c :=
    (Category.assoc _ _ _).trans (congrArg (α.app (c.obj 0) ▷ Δ[k] ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (chainPush G c ≫ ·) hh)))
  exact key (chainPush F c ≫ nerveMapNat α ≫ h) (α.app (c.obj 0) ▷ Δ[k] ≫ chainPush G c ≫ h)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) (chainPush_nerveMapNat α c)).trans
      (Category.assoc _ _ _))) _ w

/-- The cells of a functor before the map of a natural transformation. -/
theorem chainCell_comp_nerveMapNat {H : I ⥤ SSet.{u}} (α : G ⟶ H)
    {h : relativeNerve F ⟶ relativeNerve G}
    (hh : h ≫ Export.relativeNerve.proj G = Export.relativeNerve.proj F)
    (hh' : (h ≫ nerveMapNat α) ≫ Export.relativeNerve.proj H = Export.relativeNerve.proj F) {k : ℕ}
    (c : ComposableArrows I k) : chainCell hh' c = chainCell hh c ≫ α.app _ := by
  have key : ∀ (σ σ' : F.obj (c.obj 0) ⊗ Δ[k] ⟶ relativeNerve H) (_ : σ = σ')
      (w : σ ≫ Export.relativeNerve.proj H = snd _ _ ≫ SSet.yonedaEquiv.symm c)
      (w' : σ' ≫ Export.relativeNerve.proj H = snd _ _ ≫ SSet.yonedaEquiv.symm c),
      pushLast (SSet.yonedaEquiv.symm c) (snd _ _) σ w =
        pushLast (SSet.yonedaEquiv.symm c) (snd _ _) σ' w' := by
    rintro σ _ rfl w w'
    rfl
  have w : (chainPush F c ≫ h) ≫ Export.relativeNerve.proj G =
      snd _ _ ≫ SSet.yonedaEquiv.symm c :=
    (Category.assoc _ _ _).trans (congrArg (chainPush F c ≫ ·) hh)
  have w' : ((chainPush F c ≫ h) ≫ nerveMapNat α) ≫ Export.relativeNerve.proj H =
      snd _ _ ≫ SSet.yonedaEquiv.symm c :=
    (Category.assoc _ _ _).trans ((congrArg ((chainPush F c ≫ h) ≫ ·) (nerveMapNat_proj α)).trans w)
  exact (key _ _ (Category.assoc _ _ _).symm _ w').trans
    (pushLast_nerveMapNat α (SSet.yonedaEquiv.symm c) (snd _ _) (chainPush F c ≫ h) w w')

end

end ComplementaryLemmas
