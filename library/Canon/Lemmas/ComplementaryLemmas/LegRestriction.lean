import Canon.AlgebraicTopology.Quasicategory.Operad.Envelope
import Canon.Lemmas.ComplementaryLemmas.UnitObject.Collapse
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# The restriction of a cospan of operations to one of its legs

Let `O^⊗` be an ∞-operad whose underlying ∞-category is a Kan complex.  An edge of `O^⊗` over an
inert map is then inert.  So the sources of the legs of the cospans `X_S ⟶ X ⟵ X_T` vary by inert
edges, and each of the two maps that restrict such a cospan to one of its legs exists.

## Main results

* `ComplementaryLemmas.InertArrows.isCoCartesianEdge_of_inert`: the edges over inert maps are inert.
* `ComplementaryLemmas.InertArrows.nonempty_legRestriction`: the two restrictions exist.
* `ComplementaryLemmas.InertArrows.nonempty_unique_legRestriction`: each of them is unique.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet
open InfinityCat FurtherTheory.InertLifts FoundationalLemmas.InfinityOperad ComplementaryLemmas.UnitObject

noncomputable section

namespace ComplementaryLemmas.InertArrows

section Inert

variable {O S : SSet.{u}}

/-- In an inner fibration over a quasicategory an edge of a fibre that is a Kan complex is
coCartesian. -/
theorem isCoCartesianEdge_of_fiber [Quasicategory S] {p : O ⟶ S} (hp : InnerFibration p)
    {s : S _⦋0⦌} [KanComplex (fiber p s)] {k : O _⦋1⦌} (hk : p.app _ k = S.σ 0 s) :
    IsCoCartesianEdge p k := by
  have h : SSet.yonedaEquiv.symm k ≫ p =
      stdSimplex.isTerminalObj₀.from _ ≫ const (X := Δ[0]) s := by
    rw [SSet.yonedaEquiv_symm_comp, hk, comp_const, Equiv.symm_apply_eq, yonedaEquiv_const_one]
  let l : Δ[1] ⟶ fiber p s :=
    pullback.lift (SSet.yonedaEquiv.symm k) (stdSimplex.isTerminalObj₀.from _) h
  have hl : (pullback.fst p (const (X := Δ[0]) s)).app _ (SSet.yonedaEquiv l) = k := by
    rw [← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans
      (SSet.yonedaEquiv.apply_symm_apply k)
  obtain ⟨I⟩ := (isInvertibleEdge_of_kanComplex (Edge.mk' (SSet.yonedaEquiv l))).nonempty_invStruct
  exact isCoCartesianEdge_of_isInvertibleEdge hp (Edge.mk' k)
    ⟨(I.map (pullback.fst p (const (X := Δ[0]) s))).ofEq hl⟩

variable {p : O ⟶ finPointedNerve.{u}}

/-- In an infinity-operad whose underlying infinity-category is a Kan complex every edge over an
inert map is inert. -/
theorem isCoCartesianEdge_of_inert (hp : SSet.IsInfinityOperad p) [KanComplex (underlyingCategory p)]
    {f : O _⦋1⦌} (hf : FinPointed.inert (p.app _ f).down.hom) : IsCoCartesianEdge p f := by
  have hO := SSet.quasicategory_of_innerFibrations_finPointedNerve p hp.1
  have hF : Quasicategory finPointedNerve.{u} :=
    SSet.quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (MorphismProperty.id_mem _ _)
  have hi : InnerFibration p := ⟨hp.1⟩
  have s₀ (x : finPointedNerve.{u} _⦋0⦌) : finPointedNerve.δ 0 (finPointedNerve.σ 0 x) = x :=
    SSet.δ_comp_σ_self_apply (S := finPointedNerve) 0 x
  have s₁ (x : finPointedNerve.{u} _⦋0⦌) : finPointedNerve.δ 1 (finPointedNerve.σ 0 x) = x :=
    SSet.δ_comp_σ_succ_apply (S := finPointedNerve) 0 x
  have t₁ (x : finPointedNerve.{u} _⦋1⦌) : finPointedNerve.δ 1 (finPointedNerve.σ 0 x) = x :=
    SSet.δ_comp_σ_succ_apply (S := finPointedNerve) 0 x
  -- factor `f` through an inert edge `e` and an edge `h` over an identity
  obtain ⟨e, he₁, hpe, he⟩ := hp.2.1 (O.δ 1 f) (p.app _ f) hf (δ_naturality_apply p 1 f).symm
  rw [isCocartesianEdge_iff] at he
  obtain ⟨T, hT₂, hT₁, hpT⟩ := he.exists_two_simplex f he₁.symm (finPointedNerve.σ 1 (p.app _ f))
    ((SSet.δ_comp_σ_succ_apply (S := finPointedNerve) 1 _).trans hpe.symm)
    (SSet.δ_comp_σ_self_apply (S := finPointedNerve) 1 _)
  have hh : p.app _ (O.δ 0 T) = finPointedNerve.σ 0 (p.app _ (O.δ 0 (O.δ 0 T))) := by
    have h : p.app _ (O.δ 0 T) = finPointedNerve.σ 0 (finPointedNerve.δ 0 (p.app _ f)) := by
      rw [δ_naturality_apply, hpT]
      exact SSet.δ_comp_σ_of_le_apply (S := finPointedNerve) (i := 0) (j := 0) (by decide) _
    rw [δ_naturality_apply p 0 (O.δ 0 T), h, s₀]
  obtain ⟨n, hn⟩ : ∃ n, p.app _ (O.δ 0 (O.δ 0 T)) = finStarVertex n :=
    ⟨(show ℕ from (p.app _ (O.δ 0 (O.δ 0 T))).down.obj 0), congrArg ULift.up (ComposableArrows.ext₀ rfl)⟩
  have hn' : p.app _ (O.δ 1 (O.δ 0 T)) = finStarVertex n := by
    rw [δ_naturality_apply, hh, s₁, hn]
  have hsrc (i : Fin n) : finPointedNerve.δ 1 (finStarEdge.{u} (FinPointed.proj n i)) =
      finStarVertex n := congrArg ULift.up (ComposableArrows.ext₀ rfl)
  choose d hd₁ hpd hd using fun i : Fin n => hp.2.1 (O.δ 0 (O.δ 0 T)) (finStarEdge (FinPointed.proj n i))
    (FinPointed.inert_proj _ i) ((hsrc i).trans hn.symm)
  choose c hc₁ hpc hc using fun i : Fin n => hp.2.1 (O.δ 1 (O.δ 0 T)) (finStarEdge (FinPointed.proj n i))
    (FinPointed.inert_proj _ i) ((hsrc i).trans hn'.symm)
  choose U hU₂ hU₀ hpU using fun i => exists_triangle_over (p := p) (h := O.δ 0 T) (hd₁ i) hh
  -- the components of `h` are edges of the fibre over `⟨1⟩`
  have hU₁ (i : Fin n) : IsCoCartesianEdge p (O.δ 1 (U i)) := by
    have hpU₁ : p.app _ (O.δ 1 (U i)) = finStarEdge (FinPointed.proj n i) := by
      rw [δ_naturality_apply, hpU, t₁, hpd]
    obtain ⟨V, hV₂, hV₁, hpV⟩ := ((isCocartesianEdge_iff _ _).1 (hc i)).exists_two_simplex
      (O.δ 1 (U i)) (by rw [hc₁, ← hU₂ i]; exact δ_comp_δ_self_apply (i := (1 : Fin 2)) (U i))
      (finPointedNerve.σ 1 (finStarEdge (FinPointed.proj n i)))
      ((SSet.δ_comp_σ_succ_apply (S := finPointedNerve) 1 _).trans (hpc i).symm)
      ((SSet.δ_comp_σ_self_apply (S := finPointedNerve) 1 _).trans hpU₁.symm)
    rw [← hV₁]
    refine IsCoCartesianEdge.long_of_triangle hi V (hV₂ ▸ (isCocartesianEdge_iff _ _).1 (hc i)) ?_
    refine isCoCartesianEdge_of_fiber (s := finStarVertex 1) hi ?_
    rw [δ_naturality_apply, hpV]
    refine (SSet.δ_comp_σ_of_le_apply (S := finPointedNerve) (i := 0) (j := 0) (by decide) _).trans ?_
    exact congrArg (finPointedNerve.σ 0) (congrArg ULift.up (ComposableArrows.ext₀ rfl))
  have hinv : O.IsInvertibleEdge (O.δ 0 T) := isInvertibleEdge_of_components
    (hp.2.2.1 n _ d hn fun i => ⟨hd₁ i, hpd i, hd i⟩)
    (hp.2.2.1 n _ (fun i => O.δ 1 (U i)) hn' fun i => ⟨?_, ?_, (isCocartesianEdge_iff _ _).2 (hU₁ i)⟩)
    hd₁ hh U hU₂ hU₀ (fun _ => rfl) hpU
  · rw [← hT₁]
    exact IsCoCartesianEdge.long_of_triangle hi T (hT₂ ▸ he)
      (isCoCartesianEdge_of_isInvertibleEdge hi (Edge.mk' (O.δ 0 T)) hinv)
  · rw [← hU₂ i]
    exact δ_comp_δ_self_apply (i := (1 : Fin 2)) (U i)
  · rw [δ_naturality_apply, hpU, t₁, hpd]

end Inert

section Square

open FinPointed

/-- In a commutative square of pointed sets whose vertical maps are injective, the upper map is
inert if the lower one restricts to an inert map between the images of the vertical maps. -/
theorem inert_of_comm {a b c d : FinPointed} {f : a ⟶ b} {g : b ⟶ d} {h : a ⟶ c} {k : c ⟶ d}
    (w : f ≫ g = h ≫ k) (hg : Function.Injective g.hom.toFun) (hh : Function.Injective h.hom.toFun)
    (hk : RestrictsInert k (Set.range h.hom.toFun) (Set.range g.hom.toFun)) : inert f := by
  intro j
  have w' (x) : g.hom.toFun (f.hom.toFun x) = k.hom.toFun (h.hom.toFun x) :=
    congrArg (fun φ : a ⟶ d => φ.hom.toFun x) w
  obtain ⟨j', hj'⟩ : ∃ j', g.hom.toFun (some j) = some j' :=
    Option.ne_none_iff_exists'.1 fun h0 => by
      simpa using hg (h0.trans g.hom.map_point.symm)
  obtain ⟨_, ⟨⟨x, rfl⟩, hx⟩, hu⟩ := hk.2 j' ⟨_, hj'⟩
  refine ⟨x, hg ((w' x).trans (hx.trans hj'.symm)), fun y hy => hh (hu _ ⟨⟨y, rfl⟩, ?_⟩)⟩
  rw [← w', hy, hj']

/-- Equal edges of the nerve of pointed sets belong to maps that are equal up to equalities of
their ends. -/
theorem mk₁_inj {a b c d : FinPointed} {f : a ⟶ b} {g : c ⟶ d}
    (h : (ULift.up (ComposableArrows.mk₁ f) : finPointedNerve.{u} _⦋1⦌) =
      ULift.up (ComposableArrows.mk₁ g)) :
    ∃ (h₀ : a = c) (h₁ : b = d), f = eqToHom h₀ ≫ g ≫ eqToHom h₁.symm := by
  have h' : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g := congrArg ULift.down h
  exact ⟨congrArg (fun F : ComposableArrows FinPointed 1 => F.obj 0) h',
    congrArg (fun F : ComposableArrows FinPointed 1 => F.obj 1) h',
    Functor.congr_hom h' (homOfLE (show (0 : Fin 2) ≤ 1 by decide))⟩

/-- A square in the nerve of pointed sets, given by two triangles with a common diagonal: the first
side of the first triangle is inert if the other sides are as in `inert_of_comm`. -/
theorem inert_of_triangles {s t : finPointedNerve.{u} _⦋2⦌}
    (h : finPointedNerve.δ 1 s = finPointedNerve.δ 1 t) {x x' y y' : FinPointed} {g : x ⟶ y}
    {g' : x' ⟶ y'} {k : y ⟶ y'} (hs : finPointedNerve.δ 0 s = ULift.up (ComposableArrows.mk₁ g'))
    (ht : finPointedNerve.δ 2 t = ULift.up (ComposableArrows.mk₁ g))
    (ht' : finPointedNerve.δ 0 t = ULift.up (ComposableArrows.mk₁ k))
    (hg' : Function.Injective g'.hom.toFun) (hg : Function.Injective g.hom.toFun)
    (hk : RestrictsInert k (Set.range g.hom.toFun) (Set.range g'.hom.toFun)) :
    inert (finPointedNerve.δ 2 s).down.hom := by
  obtain ⟨s⟩ := s
  obtain ⟨t⟩ := t
  obtain ⟨a, b, c, e, f, rfl⟩ := ComposableArrows.mk₂_surjective s
  obtain ⟨a', b', c', e', f', rfl⟩ := ComposableArrows.mk₂_surjective t
  obtain ⟨h₁, h₂, e₁⟩ := mk₁_inj ((congrArg ULift.up (nerve.δ₀_mk₂_eq e f)).symm.trans hs)
  obtain ⟨h₃, h₄, e₂⟩ := mk₁_inj ((congrArg ULift.up (nerve.δ₂_mk₂_eq e' f')).symm.trans ht)
  obtain ⟨h₅, h₆, e₃⟩ := mk₁_inj ((congrArg ULift.up (nerve.δ₀_mk₂_eq e' f')).symm.trans ht')
  obtain ⟨h₇, h₈, w⟩ := mk₁_inj ((congrArg ULift.up (nerve.δ₁_mk₂_eq e f)).symm.trans
    (h.trans (congrArg ULift.up (nerve.δ₁_mk₂_eq e' f'))))
  subst h₁ h₂ h₃ h₄ h₇ h₈
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e₁ e₂ e₃ w
  subst e₁ e₂ e₃
  rw [show finPointedNerve.{u}.δ 2 (ULift.up (ComposableArrows.mk₂ e f)) =
    ULift.up (ComposableArrows.mk₁ e) from congrArg ULift.up (nerve.δ₂_mk₂_eq e f)]
  exact inert_of_comm w hg' hg hk

end Square

/-- Evaluation at a vertex `c`, on an edge: the value at the degenerate edge of `c`. -/
theorem evalAt_app_edge {K X Y : SSet.{u}} (f : Y ⟶ (ihom K).obj X) (c : K _⦋0⦌) (v : Y _⦋1⦌) :
    (f ≫ evalAt X c).app _ v = (uncurry f).app _ (K.σ 0 c, v) := by
  have h : f ≫ evalAt X c = lift (const c) (𝟙 Y) ≫ uncurry f := by
    rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id, uncurry_eq,
      lift_whiskerLeft_assoc, Category.id_comp]
  rw [h]
  refine congrArg ((uncurry f).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
  exact congrArg (fun φ => K.map φ c)
    (congrArg Quiver.Hom.op (Subsingleton.elim ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0) _))

/-- The map named by the value of `f` at a vertex `y`, on an edge: the value at the degenerate edge
of `y`. -/
theorem homOfVertex_app_edge {K X Y : SSet.{u}} (f : Y ⟶ (ihom K).obj X) (k : K _⦋1⦌)
    (y : Y _⦋0⦌) : (homOfVertex (f.app _ y)).app _ k = (uncurry f).app _ (k, Y.σ 0 y) := by
  rw [homOfVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_natural_left, SSet.yonedaEquiv_symm_zero,
    lift_whiskerLeft_assoc]
  refine congrArg ((uncurry f).app (op ⦋1⦌)) (Prod.ext rfl ?_)
  exact congrArg (fun φ => Y.map φ y)
    (congrArg Quiver.Hom.op (Subsingleton.elim _ (SimplexCategory.σ 0)))

/-- Both legs of the horn end at its cone point. -/
theorem hornLeg_target (i : Fin 2) :
    (Λ[2, 2] : SSet.{u}).δ 0 (hornLeg i) = hornConePoint := by
  fin_cases i <;> apply Subtype.ext <;> apply SSet.stdSimplex.ext <;> intro j <;>
    fin_cases j <;> rfl

/-- The sources of the legs of a cospan presentation: a morphism of the covers restricts to an inert
map between them. -/
theorem inert_legSource (κ : CospanPresentation.{u}) (i : Fin 2) (v : binaryCoverOperad.{u} _⦋1⦌) :
    FinPointed.inert
      ((κ.toFun ≫ evalAt _ ((Λ[2, 2] : SSet.{u}).δ 1 (hornLeg i))).app _ v).down.hom := by
  let L : SSet.{u} := Λ[2, 2]
  let Q := binaryCoverOperad.{u}
  let G := uncurry κ.toFun
  have face (j : Fin 3) (a : L _⦋2⦌) (b : Q _⦋2⦌) :
      finPointedNerve.δ j (G.app _ (a, b)) = G.app _ (L.δ j a, Q.δ j b) :=
    (δ_naturality_apply G j (a, b)).symm
  obtain ⟨v, rfl⟩ := ULift.up_surjective v
  obtain ⟨x, y, α, rfl⟩ := ComposableArrows.mk₁_surjective v
  let v : Q _⦋1⦌ := ULift.up (ComposableArrows.mk₁ α)
  have hv₀ : Q.δ 0 v = ULift.up (ComposableArrows.mk₀ y) :=
    congrArg ULift.up (ComposableArrows.ext₀ rfl)
  have hv₁ : Q.δ 1 v = ULift.up (ComposableArrows.mk₀ x) :=
    congrArg ULift.up (ComposableArrows.ext₀ rfl)
  obtain ⟨m, ι, hι, hinj, hr⟩ := κ.leg x i
  obtain ⟨m', ι', hι', hinj', hr'⟩ := κ.leg y i
  have e₂ : G.app _ (hornLeg i, Q.σ 0 (Q.δ 1 v)) = finStarEdge ι :=
    (homOfVertex_app_edge κ.toFun (hornLeg i) (Q.δ 1 v)).symm.trans
      ((congrArg (fun z => (homOfVertex (κ.toFun.app _ z)).app _ (hornLeg i)) hv₁).trans hι)
  have e₀ : G.app _ (hornLeg i, Q.σ 0 (Q.δ 0 v)) = finStarEdge ι' :=
    (homOfVertex_app_edge κ.toFun (hornLeg i) (Q.δ 0 v)).symm.trans
      ((congrArg (fun z => (homOfVertex (κ.toFun.app _ z)).app _ (hornLeg i)) hv₀).trans hι')
  have e₁ : G.app _ (L.σ 0 (L.δ 0 (hornLeg i)), v) =
      ULift.up (ComposableArrows.mk₁ (C := FinPointed) α.1) := by
    refine (evalAt_app_edge κ.toFun (L.δ 0 (hornLeg i)) v).symm.trans ?_
    refine (congrArg (fun c => (κ.toFun ≫ evalAt _ c).app _ v) (hornLeg_target i)).trans ?_
    refine (congrArg (fun φ => φ.app _ v) κ.eval_cone).trans ?_
    exact congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).trans (Category.id_comp _)).symm)
  -- the faces of a pair of degenerate simplices
  have pair {j : Fin 3} {a : L _⦋2⦌} {b : Q _⦋2⦌} {a' : L _⦋1⦌} {b' : Q _⦋1⦌} (ha : L.δ j a = a')
      (hb : Q.δ j b = b') : finPointedNerve.δ j (G.app _ (a, b)) = G.app _ (a', b') :=
    (face j a b).trans (congrArg (G.app (op ⦋1⦌)) (Prod.ext ha hb))
  have self₀ {X : SSet.{u}} (z : X _⦋1⦌) : X.δ 0 (X.σ 0 z) = z := δ_comp_σ_self_apply 0 z
  have succ₀ {X : SSet.{u}} (z : X _⦋1⦌) : X.δ 1 (X.σ 0 z) = z := δ_comp_σ_succ_apply 0 z
  have self₁ {X : SSet.{u}} (z : X _⦋1⦌) : X.δ 1 (X.σ 1 z) = z := δ_comp_σ_self_apply 1 z
  have succ₁ {X : SSet.{u}} (z : X _⦋1⦌) : X.δ 2 (X.σ 1 z) = z := δ_comp_σ_succ_apply 1 z
  have lt {X : SSet.{u}} (z : X _⦋1⦌) : X.δ 0 (X.σ 1 z) = X.σ 0 (X.δ 0 z) :=
    δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) z
  have gt {X : SSet.{u}} (z : X _⦋1⦌) : X.δ 2 (X.σ 0 z) = X.σ 0 (X.δ 1 z) :=
    δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) z
  have key := inert_of_triangles (s := G.app _ (L.σ 0 (hornLeg i), Q.σ 1 v))
    (t := G.app _ (L.σ 1 (hornLeg i), Q.σ 0 v))
    ((pair (succ₀ _) (self₁ _)).trans (pair (self₁ _) (succ₀ _)).symm)
    ((pair (self₀ _) (lt _)).trans e₀) ((pair (succ₁ _) (gt _)).trans e₂)
    ((pair (lt _) (self₀ _)).trans e₁) hinj' hinj (by
      rw [hr, hr']
      split_ifs
      exacts [α.2.1, α.2.2])
  have h₂ := (pair (gt (hornLeg i)) (succ₁ v)).trans
    (evalAt_app_edge κ.toFun (L.δ 1 (hornLeg i)) v).symm
  rwa [h₂] at key

variable {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}

/-- The arrow that a map `F` from `K` to `X` gives for an edge `k` of `K`. -/
theorem edgeOfArrowVertex_pre {K X : SSet.{u}} (k : K _⦋1⦌) (F : ((ihom K).obj X) _⦋0⦌) :
    edgeOfArrowVertex (((pre (SSet.yonedaEquiv.symm k)).app X).app _ F) =
      (homOfVertex F).app _ k := by
  have h : homOfVertex (((pre (SSet.yonedaEquiv.symm k)).app X).app _ F) =
      SSet.yonedaEquiv.symm k ≫ homOfVertex F := by
    rw [homOfVertex, homOfVertex, ← SSet.yonedaEquiv_symm_comp, uncurry_pre_app,
      lift_whiskerRight_assoc, comp_lift_assoc, Category.comp_id, Category.id_comp,
      stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm k ≫ _)
        (stdSimplex.isTerminalObj₀.from _)]
  refine (congrArg SSet.yonedaEquiv h).trans ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The two restrictions exist when the underlying ∞-category of `O^⊗` is a Kan complex. -/
theorem nonempty_legRestriction (κ : CospanPresentation.{u}) (hp : SSet.IsInfinityOperad p)
    [KanComplex (underlyingCategory p)] (i : Fin 2) : Nonempty (LegRestriction κ p i) := by
  let K : SSet.{u} := Λ[2, 2]
  have nat (k : K _⦋0⦌) : (ihom K).map p ≫ evalAt _ k = evalAt O k ≫ p := by
    rw [evalAt, evalAt, Category.assoc, ← ihom.ev_naturality]
    simp only [comp_lift_assoc, lift_whiskerLeft_assoc, comp_const, Category.comp_id,
      Category.id_comp]
  let f : correspondenceOperad κ p ⟶ (ihom K).obj O := pullback.fst _ _
  let g : correspondenceOperad κ p ⟶ binaryCoverOperad.{u} := pullback.snd _ _
  have hc : f ≫ (ihom K).map p = g ≫ κ.toFun := pullback.condition
  let a : correspondenceOperad κ p ⟶ (ihom Δ[1]).obj O :=
    f ≫ (pre (SSet.yonedaEquiv.symm (hornLeg i))).app O
  let s : correspondenceOperad κ p ⟶ O := a ≫ evalAt O (stdSimplex.obj₀Equiv.symm 0)
  -- the source of the leg lies over the source of the leg of `κ`
  have hs : s ≫ p = g ≫ κ.toFun ≫ evalAt _ (K.δ 1 (hornLeg i)) := by
    have h : (pre (SSet.yonedaEquiv.symm (hornLeg i))).app O ≫
        evalAt O (stdSimplex.obj₀Equiv.symm 0) = evalAt O (K.δ 1 (hornLeg i)) := by
      rw [← yonedaEquiv_symm_app_zero (X := K) (hornLeg i), evalAt, evalAt, ← Category.assoc,
        comp_lift, comp_const, Category.comp_id]
      have : lift (const (stdSimplex.obj₀Equiv.symm 0))
          ((pre (SSet.yonedaEquiv.symm (hornLeg i))).app O) =
          lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
            Δ[1] ◁ (pre (SSet.yonedaEquiv.symm (hornLeg i))).app O := by
        simp only [lift_whiskerLeft, Category.id_comp]
      rw [this, Category.assoc, id_tensor_pre_app_comp_ev, lift_whiskerRight_assoc, const_comp]
    have h' : s = f ≫ evalAt O (K.δ 1 (hornLeg i)) :=
      (Category.assoc _ _ _).trans (congrArg (f ≫ ·) h)
    exact (congrArg (· ≫ p) h').trans ((Category.assoc f _ p).trans ((congrArg (f ≫ ·)
      (nat _).symm).trans ((Category.assoc f _ _).symm.trans
        ((congrArg (· ≫ evalAt _ _) hc).trans (Category.assoc _ _ _)))))
  -- the leg lies over the leg of `κ`, which is injective
  have ha (w : (correspondenceOperad κ p) _⦋0⦌) : p.app _ (edgeOfArrowVertex (a.app _ w)) =
      (homOfVertex (κ.toFun.app _ (g.app _ w))).app _ (hornLeg i) := by
    have h : uncurry f ≫ p = uncurry (g ≫ κ.toFun) :=
      (uncurry_natural_right _ _).symm.trans (congrArg uncurry hc)
    refine (congrArg (p.app (op ⦋1⦌)) ((edgeOfArrowVertex_pre (hornLeg i) (f.app _ w)).trans
      (homOfVertex_app_edge f _ w))).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) _).trans
      (homOfVertex_app_edge (g ≫ κ.toFun) _ w).symm
  refine ⟨⟨pullback.lift (Subcomplex.lift s ?_) (Subcomplex.lift a ?_) rfl,
    (pullback.lift_snd_assoc _ _ _ _).trans rfl⟩⟩
  · refine le_sSup (s := Set.ofPred fun A : O.Subcomplex =>
      ∀ s ∈ A.obj (op ⦋1⦌), IsInertOver p s) ?_
    rintro _ ⟨w, rfl⟩
    have h : FinPointed.inert (p.app _ (s.app _ w)).down.hom := by
      rw [show p.app _ (s.app _ w) = _ from congrArg (fun φ => φ.app _ w) hs]
      exact inert_legSource κ i (g.app _ w)
    exact ⟨h, (isCocartesianEdge_iff _ _).2 (isCoCartesianEdge_of_inert hp h)⟩
  · refine le_sSup (s := Set.ofPred fun A : ((ihom Δ[1]).obj O).Subcomplex =>
      ∀ s ∈ A.obj (op ⦋0⦌), IsActiveOver p (edgeOfArrowVertex s)) ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, g.app _ w = ULift.up (ComposableArrows.mk₀ x) :=
      ⟨(g.app _ w).down.obj 0, congrArg ULift.up (ComposableArrows.ext₀ rfl)⟩
    obtain ⟨m, ι, hι, hinj, -⟩ := κ.leg x i
    have h : p.app _ (edgeOfArrowVertex (a.app _ w)) = finStarEdge ι := by
      rw [ha, hx]
      exact hι
    rw [IsActiveOver, h]
    exact fun b hb => hinj (hb.trans ι.hom.map_point.symm)

/-- **There is exactly one restriction** of the cospans of operations to each of their legs when the
underlying ∞-category of `O^⊗` is a Kan complex. -/
theorem nonempty_unique_legRestriction (κ : CospanPresentation.{u}) (hp : SSet.IsInfinityOperad p)
    [KanComplex (underlyingCategory p)] (i : Fin 2) : Nonempty (Unique (LegRestriction κ p i)) := by
  obtain ⟨r⟩ := nonempty_legRestriction κ hp i
  refine ⟨⟨⟨r⟩, fun ⟨f, hf⟩ => ?_⟩⟩
  have h : f ≫ pullback.snd _ _ = r.toHom ≫ pullback.snd _ _ := by
    rw [← cancel_mono (activeArrowCategory p).ι]
    simpa [operadicEnvelope.arrow] using hf.trans r.restrict.symm
  have h' : f = r.toHom := by
    refine pullback.hom_ext ?_ h
    rw [← cancel_mono (trivialSuboperad p).ι]
    simp only [Category.assoc, pullback.condition, reassoc_of% h]
  subst h'
  rfl

end ComplementaryLemmas.InertArrows
