/-
Tests for the operation of a planar arc diagram on morphisms of the cobordism categories.
-/
import Canon.BarNatan.MorphismOperation
import Canon.BarNatan.PlanarComposition.Sanity
import Canon.Lemmas.BarNatan.CobordismOperation
import Canon.Lemmas.BarNatan.KhovanovFunctor
import Canon.Lemmas.BarNatan.PlanarOperation
import Canon.Lemmas.BarNatan.PlanarOperationAssoc
import Canon.Lemmas.BarNatan.PlanarUnit
import Canon.Lemmas.BarNatan.PlanarRadial
import Canon.Lemmas.BarNatan.WireAct

/-!
# Tests for the operation of a planar arc diagram on morphisms

The value of `BarNatan.ArcDiagram.coblMap` is the class of the combination glued from any formal
combinations of cobordisms that represent the morphisms, and the only morphism with this
property.  It is additive in each hole, and not in the family as a whole; it respects identities
and composition, and the relations `S` and `T` in a hole; degrees add up; it is determined by its
values on cobordisms; and it satisfies the associativity law for diagrams placed into the holes of
a diagram and the unit law for the radial diagrams.

On the closed crossing it sends the saddle to the pair of pants, and a saddle followed by a
backward saddle to a handle, and the pair of pants is not zero; along a strand handles add up, and closed components are kept.
-/

namespace BarNatan

namespace MorphismOperationSanity

open CategoryTheory ArcDiagram PlanarCompositionSanity

section General

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The combinations by which the morphisms are represented do not matter: for every family of
formal combinations of cobordisms, the operation of a planar arc diagram sends their classes to
the class of the combination glued from them.  So formal combinations with the same classes, hole
by hole, are glued to combinations with the same class: the relations `S`, `T` and `4Tu` in the
holes hold in the glued surfaces. -/
theorem coblMap_cls (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {P P' : ∀ i, Smoothing (ks i)}
    (x : ∀ i, Cobordism (P i) (P' i) →₀ ℤ) :
    D.coblMap hD (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
      (fun i => cls (x i)) = D.mapClass x :=
  (D.mapClass_eq_coblMap hD (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
    (fun i => cls (x i)) x fun _ => rfl).symm

/-- Families of formal combinations of cobordisms that are related hole by hole by the local
relations and their composites, and so represent the same morphisms, are glued to combinations
with the same class; and this class is the value of the operation at the morphisms that they
represent. -/
theorem coblMap_of_compClosure (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {X Y : ∀ i, Cob3l (ks i)} (x y : ∀ i, (X i).as ⟶ (Y i).as)
    (h : ∀ i, HomRel.CompClosure (localRel (ks i)) (x i) (y i)) :
    D.mapClass x = D.mapClass y ∧
      D.coblMap hD (X := X) (Y := Y)
        (fun i => (CategoryTheory.Quotient.functor (localRel (ks i))).map (x i)) = D.mapClass y :=
  ⟨D.mapClass_congr hD x y h,
    (D.mapClass_eq_coblMap hD (X := X) (Y := Y) _ y fun i => (Quot.sound (h i)).symm).symm⟩

/-- The operation of a planar arc diagram on the morphisms of the categories `Cob3l`, which is
defined from this gluing, sends the classes of cobordisms to the class of the surface glued from
them. -/
theorem coblMap_homMk (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {P P' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (P i) (P' i)) :
    D.coblMap hD (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
      (fun i => Cob3l.homMk (C i)) = Cob3l.homMk (D.map C) :=
  D.coblOp_map hD C

/-- Every morphism of `Cob3l k` is the class of a formal combination of cobordisms. -/
theorem exists_cls {O O' : Smoothing k} (f : Cob3l.of O ⟶ Cob3l.of O') : ∃ x, cls x = f :=
  ⟨_, (CategoryTheory.Quotient.functor (localRel k)).map_preimage f⟩

/-- The value of the operation at the classes of formal combinations of cobordisms: the sum, over
the choices of one cobordism from each combination, of the class of the surface glued from the
chosen cobordisms, multiplied by the product of their coefficients.  Since every morphism is such
a class, this determines the operation. -/
theorem coblMap_cls_eq_sum (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {P P' : ∀ i, Smoothing (ks i)} (x : ∀ i, Cobordism (P i) (P' i) →₀ ℤ) :
    D.coblMap hD (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
        (fun i => cls (x i)) =
      ∑ c ∈ Fintype.piFinset fun i => (x i).support,
        (∏ i, x i (c i)) • Cob3l.homMk (D.map c) :=
  coblMap_cls D hD x

/-- The two steps of the last test side by side: the operation sends the classes of formal
combinations of cobordisms to the class of the combination glued from them, and this glued
class is the sum, over the choices of one cobordism from each combination, of the class of the
glued cobordism multiplied by the product of the coefficients. -/
theorem coblMap_cls_mapClass (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {P P' : ∀ i, Smoothing (ks i)} (x : ∀ i, Cobordism (P i) (P' i) →₀ ℤ) :
    D.coblMap hD (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
        (fun i => cls (x i)) = D.mapClass x ∧
      D.mapClass x = ∑ c ∈ Fintype.piFinset fun i => (x i).support,
        (∏ i, x i (c i)) • Cob3l.homMk (D.map c) :=
  ⟨coblMap_cls D hD x, rfl⟩

/-- The value of the operation at a family of morphisms is the only morphism that is the class
of the combination glued from every family of formal combinations of cobordisms representing
them: nothing is chosen. -/
theorem coblMap_eq_iff (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {X Y : ∀ i, Cob3l (ks i)}
    (f : ∀ i, X i ⟶ Y i)
    (g : Cob3l.of (D.smoothing fun i => (X i).smoothing) ⟶
      Cob3l.of (D.smoothing fun i => (Y i).smoothing)) :
    D.coblMap hD f = g ↔
      ∀ x : ∀ i, Cobordism (X i).smoothing (Y i).smoothing →₀ ℤ,
        (∀ i, (CategoryTheory.Quotient.functor (localRel (ks i))).map
          (X := (X i).as) (Y := (Y i).as) (x i) = f i) → D.mapClass x = g :=
  ⟨fun h x hx => (D.mapClass_eq_coblMap hD f x hx).trans h, fun h =>
    (D.mapClass_eq_coblMap hD f _ fun i =>
      (CategoryTheory.Quotient.functor (localRel (ks i))).map_preimage (f i)).symm.trans
      (h _ fun i => (CategoryTheory.Quotient.functor (localRel (ks i))).map_preimage (f i))⟩

/-- The operation is additive in the morphism placed into one hole. -/
theorem coblMap_update_add (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {X Y : ∀ i, Cob3l (ks i)}
    (f : ∀ i, X i ⟶ Y i) (i : ι) (g h : X i ⟶ Y i) :
    D.coblMap hD (Function.update f i (g + h)) =
      D.coblMap hD (Function.update f i g) + D.coblMap hD (Function.update f i h) :=
  D.isSlotAdditive_coblOp hD X Y f i g h

/-- The zero morphism in one hole gives the zero morphism. -/
theorem coblMap_update_zero (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {X Y : ∀ i, Cob3l (ks i)}
    (f : ∀ i, X i ⟶ Y i) (i : ι) :
    D.coblMap hD (Function.update f i 0) = 0 :=
  (D.isSlotAdditive_coblOp hD).map_update_zero f i

/-- The operation is multilinear in the holes, not linear in the family: multiplying the morphism
in every hole by `2` multiplies the result by `2` for each hole. -/
theorem coblMap_two_zsmul (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {X Y : ∀ i, Cob3l (ks i)}
    (f : ∀ i, X i ⟶ Y i) :
    D.coblMap hD (fun i => (2 : ℤ) • f i) = (2 : ℤ) ^ Fintype.card ι • D.coblMap hD f := by
  have h := (D.isSlotAdditive_coblOp hD).map_zsmul (fun _ => (2 : ℤ)) f
  rw [Finset.prod_const, Finset.card_univ] at h
  exact h

/-- The operation sends identities to the identity and composites, hole by hole, to the
composite: the planar operations commute with the compositions of the categories. -/
theorem coblMap_id_comp (D : ArcDiagram ι ks k) (hD : D.IsDrawable) :
    (∀ X : ∀ i, Cob3l (ks i), D.coblMap hD (fun i => 𝟙 (X i)) =
        𝟙 (Cob3l.of (D.smoothing fun i => (X i).smoothing))) ∧
      ∀ (X Y Z : ∀ i, Cob3l (ks i)) (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i),
        D.coblMap hD (fun i => f i ≫ g i) = D.coblMap hD f ≫ D.coblMap hD g :=
  ⟨D.coblMap_id hD, fun _ _ _ => D.coblMap_comp hD⟩

/-- The relation `S` in a hole: a cobordism with a closed sphere, placed into a hole, gives
zero. -/
theorem coblMap_sphere (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {P P' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (P i) (P' i)) (i₀ : ι) (h : 0 ∈ (C i₀).closed) :
    D.coblMap hD (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
      (fun i => Cob3l.homMk (C i)) = 0 :=
  (coblMap_homMk D hD C).trans (Cob3l.homMk_eq_zero_of_sphere _ (D.zero_mem_closed_map C i₀ h))

/-- The relation `T` in a hole: a closed torus next to a cobordism in a hole doubles the
result. -/
theorem coblMap_torus (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {P P' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (P i) (P' i)) (i₀ : ι) (C₀ : Cobordism (P i₀) (P' i₀)) :
    D.coblMap hD (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
      (fun i => Cob3l.homMk (Function.update C i₀ (C₀.addClosed 1) i)) =
      2 • D.coblMap hD (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
        (fun i => Cob3l.homMk (Function.update C i₀ C₀ i)) :=
  (coblMap_homMk D hD _).trans ((congrArg Cob3l.homMk (D.map_update_addClosed C i₀ C₀ 1)).trans
    ((Cob3l.homMk_addClosed_one _).trans ((two_nsmul _).symm.trans
      (congrArg (fun m => 2 • m) (coblMap_homMk D hD _).symm))))

/-- The surface glued from cobordisms in the holes of a planar arc diagram: its closed components
are those of the pieces, and twice the genus of a component is `2`, minus its boundary circles,
minus half the number of its boundary points, minus the weights of its pieces; this number is
even and not negative, so that nothing is rounded. -/
theorem coblMap_homMk_genus (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {P P' : ∀ i, Smoothing (ks i)} (C : ∀ i, Cobordism (P i) (P' i)) :
    D.coblMap hD (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
        (fun i => Cob3l.homMk (C i)) = Cob3l.homMk (D.map C) ∧
      (D.map C).closed = ∑ i, (C i).closed ∧
      ∀ x : Port (D.smoothing P) (D.smoothing P'), (2 * (D.map C).genus x : ℤ) =
        2 - circleCount (D.smoothing P) (D.smoothing P')
            (Finset.univ.filter fun y => D.outPort P P' y ∈ D.mapCls C (D.outPort P P' x))
          - (pointCount (Finset.univ.filter fun y =>
              D.outPort P P' y ∈ D.mapCls C (D.outPort P P' x)) / 2 : ℕ)
          - D.mapWeight C (D.mapCls C (D.outPort P P' x)) :=
  ⟨coblMap_homMk D hD C, rfl, fun x =>
    (hD.exists_isCheckerboard fun i => (P i).even).elim fun t ht =>
      D.two_mul_mapGenus t ht (hD.smoothing_pair P) (hD.smoothing_pair P') C (D.outPort P P' x)⟩

/-- Degrees are additive under planar operations: the operation sends cobordisms placed into the
holes to the class of the cobordism glued from them, whose degree is the sum of their degrees. -/
theorem coblMap_degree (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {P P' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, Cobordism (P i) (P' i)) :
    D.coblMap hD (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
        (fun i => Cob3l.homMk (C i)) = Cob3l.homMk (D.map C) ∧
      degree (D.map C) = ∑ i, degree (C i) :=
  ⟨D.coblOp_map hD C, D.degree_map hD C⟩


/-- The operation is determined by its values on cobordisms: a functor on the product of the
categories of the holes that is additive in each hole, places smoothings into the holes of `D`
and sends cobordisms to the class of the cobordism glued from them, sends every family of
morphisms to its image under the operation. -/
theorem coblMap_unique (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (F : (∀ i, Cob3l (ks i)) ⥤ Cob3l k) (hF : IsSlotAdditive F)
    (hobj : ∀ X : ∀ i, Cob3l (ks i), F.obj X = Cob3l.of (D.smoothing fun i => (X i).smoothing))
    (hmap : ∀ (P P' : ∀ i, Smoothing (ks i)) (C : ∀ i, Cobordism (P i) (P' i)),
      F.map (X := fun i => Cob3l.of (P i)) (Y := fun i => Cob3l.of (P' i))
        (fun i => Cob3l.homMk (C i)) =
        eqToHom (hobj _) ≫ Cob3l.homMk (D.map C) ≫ eqToHom (hobj _).symm)
    {X Y : ∀ i, Cob3l (ks i)} (f : ∀ i, X i ⟶ Y i) :
    F.map (f : X ⟶ Y) = eqToHom (hobj X) ≫ D.coblMap hD f ≫ eqToHom (hobj Y).symm := by
  obtain rfl : F = D.cobLift hD :=
    multiLift_unique (fun i => localRel (ks i)) (D.cobQuot hD) (D.killsRel_cobQuot hD) F hF hobj
      fun P P' C => hmap P P' C
  rw [D.coblMap_eq_cobLift_map hD f]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end General

section Associativity

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}

/-- The associativity law of the planar algebra of cobordisms: for planar arc diagrams `E i`
placed into the holes of a planar arc diagram `D`, placing morphisms into the holes of the `E i`
and the results into the holes of `D` is, through isomorphisms natural in all families of
morphisms, the operation of the diagram `D.subst E` obtained by the substitution, which is
planar. -/
theorem coblMap_subst (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable) :
    ∃ ψ : ∀ X : ∀ x : Σ i, κ i, Cob3l (ls x.1 x.2),
        Cob3l.of (D.smoothing fun i => (E i).smoothing fun j => (X ⟨i, j⟩).smoothing) ≅
          Cob3l.of ((D.subst E).smoothing fun x => (X x).smoothing),
      ∀ (X Y : ∀ x : Σ i, κ i, Cob3l (ls x.1 x.2)) (f : ∀ x, X x ⟶ Y x),
        D.coblMap hD (X := fun i => Cob3l.of ((E i).smoothing fun j => (X ⟨i, j⟩).smoothing))
            (Y := fun i => Cob3l.of ((E i).smoothing fun j => (Y ⟨i, j⟩).smoothing))
            (fun i => (E i).coblMap (hE i) fun j => f ⟨i, j⟩) ≫ (ψ Y).hom =
          (ψ X).hom ≫ (D.subst E).coblMap (hD.subst hE) f :=
  D.exists_coblOp_subst_iso hD E hE (hD.subst hE)

/-- The diagram obtained by the substitution of planar arc diagrams into a planar arc diagram is
planar, so that the associativity law applies to all planar arc diagrams. -/
theorem subst_isDrawable (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable) :
    (D.subst E).IsDrawable :=
  hD.subst hE

end Associativity

section Unit

/-- The unit law of the planar algebra of cobordisms: for every number `k` of boundary points the
operation of the radial diagram is the identity, through the classes of cobordisms `ρ O` from the
smoothing `O` placed into the hole of the radial diagram to `O` itself, which are invertible as
cobordisms and natural in all morphisms of `Cob3l k`. -/
theorem coblMap_radial_natural (k : ℕ) :
    ∃ (ρ : ∀ O : Smoothing k, Cobordism ((radial k).smoothing fun _ => O) O)
      (ρ' : ∀ O : Smoothing k, Cobordism O ((radial k).smoothing fun _ => O)),
      (∀ O, (ρ O).comp (ρ' O) = Cobordism.id _) ∧ (∀ O, (ρ' O).comp (ρ O) = Cobordism.id _) ∧
        ∀ (X Y : Cob3l k) (f : X ⟶ Y),
          (radial k).coblMap (isDrawable_radial k) (X := fun _ => X) (Y := fun _ => Y)
              (fun _ => f) ≫ Cob3l.homMk (ρ Y.smoothing) =
            Cob3l.homMk (ρ X.smoothing) ≫ f := by
  obtain ⟨ρ, ρ', h1, h2, hn⟩ := ArcDiagram.exists_radial_map_iso k
  refine ⟨ρ, ρ', h1, h2, fun X Y f => ?_⟩
  have hX : ∀ Z : Fin 1 → Cob3l k, Z = fun _ => Z default := fun Z =>
    funext fun i => congrArg Z (Subsingleton.elim i default)
  have key := Cob3l.naturality_of_homMk (G := (radial k).coblOp (isDrawable_radial k))
    (G' := Pi.eval (fun _ : Fin 1 => Cob3l k) default)
    ((radial k).isSlotAdditive_coblOp (isDrawable_radial k)) isSlotAdditive_eval
    (fun Z => eqToHom (congrArg ((radial k).coblOp (isDrawable_radial k)).obj (hX Z)) ≫
      Cob3l.homMk (ρ (Z default).smoothing)) ?_ (X := fun _ => X) (Y := fun _ => Y) (fun _ => f)
  · exact ((congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans key).trans
      (congrArg (· ≫ f) (Category.id_comp _))
  · intro P P' C
    obtain ⟨O, rfl⟩ : ∃ O, P = fun _ => O :=
      ⟨P default, funext fun i => congrArg P (Subsingleton.elim i default)⟩
    obtain ⟨O', rfl⟩ : ∃ O', P' = fun _ => O' :=
      ⟨P' default, funext fun i => congrArg P' (Subsingleton.elim i default)⟩
    obtain ⟨C₀, rfl⟩ : ∃ C₀ : Cobordism O O', C = fun _ => C₀ :=
      ⟨C default, funext fun i => by obtain rfl := Subsingleton.elim i default; rfl⟩
    have e : Cob3l.homMk ((radial k).map fun _ => C₀) ≫ Cob3l.homMk (ρ O') =
        Cob3l.homMk (ρ O) ≫ Cob3l.homMk C₀ := by
      rw [Cob3l.homMk_comp, Cob3l.homMk_comp, hn]
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      ((congrArg (· ≫ Cob3l.homMk (ρ O'))
        ((radial k).coblOp_map (isDrawable_radial k) fun _ => C₀)).trans e)).trans
      (congrArg (· ≫ Cob3l.homMk C₀) (Category.id_comp _)).symm

end Unit

section Examples

/-- A saddle followed by the backward saddle, both placed into the closed crossing, compose in
`Cob3l 0` to the connected surface of genus `1` between the closed `0`-smoothing and itself: the
loop gets a handle. -/
theorem coblMap_closure_saddle :
    closure.coblMap closure_isDrawable (X := fun _ => Cob3l.of (crossingSmoothing false false))
        (Y := fun _ => Cob3l.of (crossingSmoothing false true)) (fun _ => Cob3l.homMk saddle) ≫
      closure.coblMap closure_isDrawable (X := fun _ => Cob3l.of (crossingSmoothing false true))
        (Y := fun _ => Cob3l.of (crossingSmoothing false false))
        (fun _ => Cob3l.homMk saddleBack) =
      Cob3l.homMk (whole (closure.smoothing fun _ => crossingSmoothing false false)
        (closure.smoothing fun _ => crossingSmoothing false false) 1) :=
  have h : closure.map (fun _ => saddle.comp saddleBack) = whole _ _ 1 :=
    Cobordism.ext' (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (congrArg₂ (· ≫ ·) (closure.coblOp_map closure_isDrawable fun _ => saddle)
    (closure.coblOp_map closure_isDrawable fun _ => saddleBack)).trans
    ((homMk_map_comp closure closure_isDrawable (fun _ => saddle) (fun _ => saddleBack)).symm.trans
      (congrArg Cob3l.homMk h))

/-- The saddle placed into the closed crossing is the pair of pants: the connected surface of
genus `0` between the loop of the closed `0`-smoothing and the two loops of the closed
`1`-smoothing. -/
theorem coblMap_closure_saddle_pants :
    closure.coblMap closure_isDrawable (X := fun _ => Cob3l.of (crossingSmoothing false false))
        (Y := fun _ => Cob3l.of (crossingSmoothing false true)) (fun _ => Cob3l.homMk saddle) =
      Cob3l.homMk (whole (closure.smoothing fun _ => crossingSmoothing false false)
        (closure.smoothing fun _ => crossingSmoothing false true) 0) :=
  (closure.coblOp_map closure_isDrawable fun _ => saddle).trans (congrArg Cob3l.homMk
    (Cobordism.ext' (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-- The saddle has degree `-1`; placed into the closed crossing it gives the class of a cobordism
of degree `-1`, the pair of pants. -/
theorem coblMap_closure_saddle_degree :
    degree saddle = -1 ∧
      ∃ E, closure.coblMap closure_isDrawable
          (X := fun _ => Cob3l.of (crossingSmoothing false false))
          (Y := fun _ => Cob3l.of (crossingSmoothing false true))
          (fun _ => Cob3l.homMk saddle) = Cob3l.homMk E ∧ degree E = -1 :=
  have h : degree saddle = -1 := by decide
  ⟨h, closure.map fun _ => saddle, closure.coblOp_map closure_isDrawable fun _ => saddle,
    ((coblMap_degree closure closure_isDrawable fun _ => saddle).2.trans
      (Fin.sum_univ_one _)).trans h⟩

/-- The saddle placed into the closed crossing is not zero in `Cob3l 0`: Khovanov's functor sees
it. -/
theorem coblMap_closure_saddle_ne_zero :
    closure.coblMap closure_isDrawable (X := fun _ => Cob3l.of (crossingSmoothing false false))
        (Y := fun _ => Cob3l.of (crossingSmoothing false true)) (fun _ => Cob3l.homMk saddle) ≠ 0 := by
  intro h
  have h2 : Cob3l.homMk (closure.map fun _ => saddle) =
      (0 : Cob3l.of (closure.smoothing fun _ => crossingSmoothing false false) ⟶
        Cob3l.of (closure.smoothing fun _ => crossingSmoothing false true)) :=
    (coblMap_homMk closure closure_isDrawable fun _ => saddle).symm.trans h
  have h0 : khovanovFunctor.map (0 : Cob3l.of (closure.smoothing fun _ => crossingSmoothing false false) ⟶
        Cob3l.of (closure.smoothing fun _ => crossingSmoothing false true)) = 0 :=
    Functor.map_zero _ _ _
  have h1 : ∀ S', ∑ S, (Pi.single ∅ 1 : Finset (closure.smoothing fun _ => crossingSmoothing false false).Loop → ℤ) S *
      Cobordism.khovanovEntry (closure.map fun _ => saddle) S S' = 0 := fun S' =>
    (khovanovFunctor_map_homMk _ _ S').symm.trans
      (congrArg (fun m => m.hom (Pi.single ∅ 1) S') ((congrArg khovanovFunctor.map h2).trans h0))
  revert h1
  decide +kernel

/-- The cobordism with two components: a surface of genus `g` that contains all the vertical
lines over the boundary points, and a surface of genus `0` that contains all the loops. -/
def split {k : ℕ} (O O' : Smoothing k) (g : ℕ) : Cobordism O O' where
  rel := Setoid.ker fun x : Port O O' => x.isLeft
  decRel := fun x y => inferInstanceAs (Decidable (x.isLeft = y.isLeft))
  rel_pair := fun _ => rfl
  rel_pair' := fun _ => rfl
  genus := fun x => if x.isLeft then g else 0
  genus_congr := fun x y (h : x.isLeft = y.isLeft) => by rw [h]
  closed := 0

/-- Curtains with one and with two handles placed along the strand form a curtain with three
handles, and the closed arc of the diagram gives a cylinder of genus `0` apart from it. -/
theorem coblMap_strand_handles :
    strand.coblMap strand_isDrawable (X := fun _ => Cob3l.of arc) (Y := fun _ => Cob3l.of arc)
        (fun i => Cob3l.homMk (whole arc arc (i.val + 1))) =
      Cob3l.homMk (split (strand.smoothing fun _ => arc) (strand.smoothing fun _ => arc) 3) :=
  (strand.coblOp_map strand_isDrawable fun i => whole arc arc (i.val + 1)).trans
    (congrArg Cob3l.homMk
      (Cobordism.ext' (by decide +kernel) (by decide +kernel) (by decide +kernel)))

/-- The cobordism made of a connected surface of genus `0` through all the ports and of closed
components of the given genera. -/
def withClosed {k : ℕ} (O O' : Smoothing k) (c : Multiset ℕ) : Cobordism O O' where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun _ => trivial
  rel_pair' := fun _ => trivial
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  closed := c

/-- The closed components of the result are those of the pieces: closed surfaces of genera `0`,
`5` in one hole and of genera `1`, `5` in the other give closed surfaces of genera `0`, `5`,
`1`, `5`. -/
theorem coblMap_bare_closed :
    (bare 2).coblMap bare_two_isDrawable (X := fun _ => Cob3l.of (loops 0))
        (Y := fun _ => Cob3l.of (loops 0))
        (fun i => Cob3l.homMk (withClosed (loops 0) (loops 0) {i.val, 5})) =
      Cob3l.homMk (withClosed ((bare 2).smoothing fun _ => loops 0)
        ((bare 2).smoothing fun _ => loops 0) {0, 5, 1, 5}) :=
  ((bare 2).coblOp_map bare_two_isDrawable fun i =>
      withClosed (loops 0) (loops 0) {i.val, 5}).trans
    (congrArg Cob3l.homMk
      (Cobordism.ext' (by decide +kernel) (by decide +kernel) (by decide +kernel)))

end Examples

end MorphismOperationSanity

end BarNatan
