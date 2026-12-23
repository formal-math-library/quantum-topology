/-
Tests for natural equivalences over a base.
-/
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.Equivalence.Sanity
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.FurtherTheory.InfinityCat.MapsOverBase
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.InnerHornInclusion
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Lemmas.InfinityCat.TruthValues
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# Tests for natural equivalences over a base

Every map is equivalent to itself over every inner fibration, and over no other map is any map
equivalent to itself; two maps that are equivalent over a base have the same image in the base
and are naturally equivalent; over a point the notion is the natural equivalence of maps to a
quasicategory, and over the target itself it is equality.  Its components are isomorphisms of
the homotopy categories of the fibres, which are quasicategories, and an objectwise invertible
transformation over the base of an inner fibration suffices.  For nerves of
categories, two functors are equivalent over a functor `P` exactly when there is a natural
isomorphism between them whose components `P` sends to identities.  So on nerves of
categories the equivalence over a functor is an equivalence relation: it is also symmetric
and transitive.  Two different sections of the projection to `{0 < 1}` from its product with
the groupoid of two isomorphic objects are equivalent over `{0 < 1}`.  The two constant maps to the nerve of `{0 < 1}` are not equivalent.  In the
category of operators of the truth values, the families `(True, False)` and `(False, True)`
are isomorphic, by the exchange of the two members, but they are not equivalent over the nerve
of pointed finite sets: the two constant maps at them are naturally equivalent and not
equivalent over the base.

An arrow is equivalent over the base to the identity arrow of its target exactly when it is
invertible and lies over an identity: an invertible edge over a degenerate edge of the base is
equivalent to the constant edge at its target, for a morphism of a category this is an
equivalence, and the arrow from `0` to `1` of `{0 < 1}` is not equivalent to the identity arrow
of `1`.
-/

namespace InfinityCat

namespace EquivalentOverSanity

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  EquivalenceSanity

variable {C D S : SSet.{u}}

/-- Every map is equivalent to itself over an inner fibration, through the constant
transformation. -/
theorem areNaturallyEquivalentOver_refl (q : D ⟶ S) [InnerFibration q] (F : C ⟶ D) :
    AreNaturallyEquivalentOver q F F := by
  refine areNaturallyEquivalentOver_of_transformation (fst C Δ[1] ≫ F) (by rw [ι₀_fst_assoc])
    (by rw [ι₁_fst_assoc]) (Category.assoc _ _ _) fun k => ?_
  exact isInvertibleEdge_of_edge_eq (f := Edge.id (F.app _ k))
    (component_fst_comp F k).symm (isInvertibleEdge_id _)

/-- Two maps that are equivalent over a base are naturally equivalent. -/
theorem areNaturallyEquivalent_of_over {q : D ⟶ S} {F G : C ⟶ D}
    (h : AreNaturallyEquivalentOver q F G) : AreNaturallyEquivalent F G := by
  obtain ⟨h, h₀, h₁, -, hh⟩ := h.exists_invertibleTransformation
  exact ⟨h, h₀, h₁, hh⟩

/-- Two maps that are equivalent over a base have the same composite with the map to the base:
both are maps over the same `p : C ⟶ S`. -/
theorem comp_eq_of_areNaturallyEquivalentOver {q : D ⟶ S} {F G : C ⟶ D}
    (h : AreNaturallyEquivalentOver q F G) : F ≫ q = G ≫ q := by
  obtain ⟨-, h, -, h₁, hq, -⟩ := h
  rw [← h₁, Category.assoc, hq, ι₁_fst_assoc]

/-- Over the target itself, whatever simplicial set it is, two maps are equivalent only if they
are equal. -/
theorem areNaturallyEquivalentOver_id_iff {F G : C ⟶ D} :
    AreNaturallyEquivalentOver (𝟙 D) F G ↔ F = G :=
  ⟨fun h => by simpa using comp_eq_of_areNaturallyEquivalentOver h,
    fun h => h ▸ areNaturallyEquivalentOver_refl _ F⟩

/-- Over a point the base puts no condition: two maps to a quasicategory are equivalent over
`Δ[0]` exactly when they are naturally equivalent. -/
theorem areNaturallyEquivalentOver_point_iff (q : D ⟶ Δ[0]) [InnerFibration q] {F G : C ⟶ D} :
    AreNaturallyEquivalentOver q F G ↔ AreNaturallyEquivalent F G :=
  ⟨areNaturallyEquivalent_of_over, fun ⟨h, h₀, h₁, hh⟩ =>
    areNaturallyEquivalentOver_of_transformation h h₀ h₁
      (stdSimplex.isTerminalObj₀.hom_ext _ _) hh⟩

/-- Outside the domain: over the inclusion of the horn `Λ[2, 1]` into `Δ[2]`, which is not an
inner fibration, the identity of the horn is not equivalent to itself. -/
theorem not_areNaturallyEquivalentOver_horn :
    ¬ AreNaturallyEquivalentOver (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι
      (𝟙 (Λ[2, 1] : SSet.{u})) (𝟙 (Λ[2, 1] : SSet.{u})) :=
  fun h => not_innerFibration_horn_two_one_ι h.innerFibration

/-- For maps equivalent over a base some transformation over the base from the first to the
second has, at every vertex, a component that is an edge of the fibre, a quasicategory, and is
an isomorphism in the homotopy category of that fibre. -/
theorem exists_isIso_homMk_fibre {q : D ⟶ S} {F G : C ⟶ D}
    (h : AreNaturallyEquivalentOver q F G) :
    ∃ h : C ⊗ Δ[1] ⟶ D, ι₀ ≫ h = F ∧ ι₁ ≫ h = G ∧
      ∀ k : C _⦋0⦌, Quasicategory (fibre q ((F ≫ q).app _ k) : SSet.{u}) ∧
        ∃ e : (fibre q ((F ≫ q).app _ k) : SSet.{u}) _⦋1⦌,
          e.1 = yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h) ∧
            IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' e).toTruncated) := by
  obtain ⟨hI, h, h₀, h₁, -, hh⟩ := h
  refine ⟨h, h₀, h₁, fun k => ?_⟩
  have : Quasicategory (fibre q ((F ≫ q).app _ k) : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨e, he, hi⟩ := hh k
  obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := hi
  exact ⟨this, e, he, (SSet.isInvertibleEdge_iff_isIso_homMk _).1
    (SSet.isInvertibleEdge_of_left_right (Edge.mk' e) σ τ)⟩

/-- For an inner fibration `q`, with nothing asked of `D` and `S`, the maps are equivalent over
`S` exactly when some transformation over `S` between them has each component invertible in the
fibre: each component has a left and a right inverse, exhibited by triangles over the degenerate
triangle at the vertex of `S` below it. -/
theorem areNaturallyEquivalentOver_iff_fibrewise (q : D ⟶ S) [InnerFibration q]
    {F G : C ⟶ D} :
    AreNaturallyEquivalentOver q F G ↔
      ∃ h : C ⊗ Δ[1] ⟶ D, ι₀ ≫ h = F ∧ ι₁ ≫ h = G ∧ h ≫ q = fst C Δ[1] ≫ F ≫ q ∧
        ∀ k : C _⦋0⦌,
          let e := Edge.mk' (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h))
          ∃ (g l : Edge (D.δ 0 e.edge) (D.δ 1 e.edge))
            (σ : Edge.CompStruct e g (Edge.id _)) (τ : Edge.CompStruct l e (Edge.id _)),
            q.app _ σ.simplex = S.σ 0 (S.σ 0 ((F ≫ q).app _ k)) ∧
              q.app _ τ.simplex = S.σ 0 (S.σ 0 ((F ≫ q).app _ k)) := by
  constructor
  · intro H
    obtain ⟨h, h₀, h₁, hq, hh⟩ := H.exists_invertibleTransformation
    exact ⟨h, h₀, h₁, hq, fun k => exists_inverses_over q (hh k) (app_component_eq hq k)⟩
  · rintro ⟨h, h₀, h₁, hq, hh⟩
    refine areNaturallyEquivalentOver_of_transformation h h₀ h₁ hq fun k => ?_
    obtain ⟨g, l, σ, τ, -, -⟩ := hh k
    exact ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩

/-- The maps over `S` from `C` to an infinity-category `D` with an inner fibration to `S` form an
infinity-category, and two of them are equivalent over `S` exactly when an invertible edge of it
joins them: the equivalence is the one of the homotopy category of the maps over the base. -/
theorem areNaturallyEquivalentOver_iff_exists_invertible_edge [Quasicategory D] (p : C ⟶ S)
    (q : D ⟶ S) [InnerFibration q] {F G : C ⟶ D} (hF : F ≫ q = p) (hG : G ≫ q = p) :
    Quasicategory (mapOver p q) ∧ (AreNaturallyEquivalentOver q F G ↔
      ∃ e : Edge (vertexOfMap F hF) (vertexOfMap G hG), InfinityCat.IsInvertibleEdge e) :=
  ⟨FurtherTheory.quasicategory_mapOver p q,
    FurtherTheory.areNaturallyEquivalentOver_iff_exists_edge hF hG⟩

section Nerve

variable {A B E : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} E]

/-- The map of an identification of two functors is the constant transformation. -/
theorem nerveHomotopy_eqToHom {F F' : A ⥤ B} (h : F = F') :
    nerveHomotopy (eqToHom h) = fst _ _ ≫ nerveMap F := by
  subst h
  exact nerveHomotopy_id F

/-- For nerves of categories, two functors `F` and `G` are equivalent over a functor `P`
exactly when there is a natural isomorphism from `F` to `G` each of whose components is sent
by `P` to an identity. -/
theorem areNaturallyEquivalentOver_nerveMap_iff (P : B ⥤ E) {F G : A ⥤ B} :
    AreNaturallyEquivalentOver (nerveMap P) (nerveMap F) (nerveMap G) ↔
      ∃ e : F ≅ G, ∀ a, ∃ h : P.obj (F.obj a) = P.obj (G.obj a),
        P.map (e.hom.app a) = eqToHom h := by
  have := innerFibration_nerveMap P
  constructor
  · intro H
    obtain ⟨h, h₀, h₁, hq, hh⟩ := H.exists_invertibleTransformation
    obtain ⟨α, hα⟩ := exists_natTrans_of_homotopy h h₀ h₁
    have : ∀ c, IsIso (α.app c) := fun c =>
      (isInvertibleEdge_nerve_iff _).1
        (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := nerve.edgeMk (α.app c)) (hα c)
          (hh (nerveEquiv.symm c)))
    have : IsIso α := NatIso.isIso_of_isIso_app α
    refine ⟨asIso α, fun a => ?_⟩
    have h1 : yonedaEquiv (lift (const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫ h ≫ nerveMap P) =
        ComposableArrows.mk₁ (P.map (α.app a)) :=
      (component_comp h (nerveMap P) _).trans
        ((congrArg ((nerveMap P).app _) (hα a)).trans (nerveMap_app_mk₁ P _))
    have hv : (nerveMap F ≫ nerveMap P).app (op ⦋0⦌) (nerveEquiv.symm a) =
        ComposableArrows.mk₀ (P.obj (F.obj a)) := ComposableArrows.ext₀ rfl
    have h2 : yonedaEquiv (lift (const (nerveEquiv.symm a)) (𝟙 Δ[1]) ≫
        fst (nerve A) Δ[1] ≫ nerveMap F ≫ nerveMap P) =
        ComposableArrows.mk₁ (𝟙 (P.obj (F.obj a))) :=
      (component_fst_comp (nerveMap F ≫ nerveMap P) _).trans
        ((congrArg (fun z => (nerve E).σ 0 z) hv).trans (nerve.σ₀_mk₀_eq _))
    rw [hq] at h1
    obtain ⟨h₁, h₂, h₃⟩ := (mk₁_eq_mk₁_iff _ _).1 (h1.symm.trans h2)
    exact ⟨h₂.symm, by simpa using h₃⟩
  · rintro ⟨e, he⟩
    choose ho hm using he
    have hFP : F ⋙ P = G ⋙ P := by
      refine CategoryTheory.Functor.ext ho fun a a' f => ?_
      have hn : P.map (F.map f) ≫ P.map (e.hom.app a') = P.map (e.hom.app a) ≫ P.map (G.map f) := by
        rw [← P.map_comp, ← P.map_comp, e.hom.naturality]
      rw [hm a, hm a'] at hn
      change P.map (F.map f) = eqToHom (ho a) ≫ P.map (G.map f) ≫ eqToHom (ho a').symm
      rw [← Category.assoc, ← hn, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hw : Functor.whiskerRight e.hom P = eqToHom hFP := by
      ext a
      rw [eqToHom_app]
      exact hm a
    refine areNaturallyEquivalentOver_of_transformation (nerveHomotopy e.hom) (ι₀_nerveHomotopy _)
      (ι₁_nerveHomotopy _) ?_ fun k => ?_
    · rw [nerveHomotopy_comp_nerveMap_eq_whiskerRight, hw, nerveHomotopy_eqToHom]
      rfl
    · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
      exact isInvertibleEdge_of_edge_eq (f := nerve.edgeMk (e.hom.app j))
        (component_nerveHomotopy e.hom j).symm ((isInvertibleEdge_nerve_iff _).2 inferInstance)

/-- For nerves of categories the equivalence over a functor is symmetric: the inverse of a
natural isomorphism whose components lie over identities has components over identities. -/
theorem areNaturallyEquivalentOver_nerveMap_symm (P : B ⥤ E) {F G : A ⥤ B}
    (h : AreNaturallyEquivalentOver (nerveMap P) (nerveMap F) (nerveMap G)) :
    AreNaturallyEquivalentOver (nerveMap P) (nerveMap G) (nerveMap F) := by
  obtain ⟨e, he⟩ := (areNaturallyEquivalentOver_nerveMap_iff P).1 h
  refine (areNaturallyEquivalentOver_nerveMap_iff P).2 ⟨e.symm, fun a => ?_⟩
  obtain ⟨ho, hm⟩ := he a
  have h1 : P.map (e.inv.app a) ≫ P.map (e.hom.app a) = 𝟙 _ := by
    rw [← P.map_comp, Iso.inv_hom_id_app, P.map_id]
  rw [hm] at h1
  refine ⟨ho.symm, ?_⟩
  calc P.map (e.symm.hom.app a)
      = (P.map (e.inv.app a) ≫ eqToHom ho) ≫ eqToHom ho.symm := by
        rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        rfl
    _ = eqToHom ho.symm := by rw [h1, Category.id_comp]

/-- For nerves of categories the equivalence over a functor is transitive: natural
isomorphisms whose components lie over identities compose to one. -/
theorem areNaturallyEquivalentOver_nerveMap_trans (P : B ⥤ E) {F G H : A ⥤ B}
    (h₁ : AreNaturallyEquivalentOver (nerveMap P) (nerveMap F) (nerveMap G))
    (h₂ : AreNaturallyEquivalentOver (nerveMap P) (nerveMap G) (nerveMap H)) :
    AreNaturallyEquivalentOver (nerveMap P) (nerveMap F) (nerveMap H) := by
  obtain ⟨e₁, he₁⟩ := (areNaturallyEquivalentOver_nerveMap_iff P).1 h₁
  obtain ⟨e₂, he₂⟩ := (areNaturallyEquivalentOver_nerveMap_iff P).1 h₂
  refine (areNaturallyEquivalentOver_nerveMap_iff P).2 ⟨e₁ ≪≫ e₂, fun a => ?_⟩
  obtain ⟨ho₁, hm₁⟩ := he₁ a
  obtain ⟨ho₂, hm₂⟩ := he₂ a
  refine ⟨ho₁.trans ho₂, ?_⟩
  rw [Iso.trans_hom, NatTrans.comp_app, P.map_comp, hm₁, hm₂, eqToHom_trans]

end Nerve

section Examples

/-- In the nerve of `{0 < 1}`, over a point, the constant maps at `0` and at `1` are not
equivalent: there is a natural transformation from the first to the second, the edge from
`0` to `1`, but it is not invertible. -/
theorem not_areNaturallyEquivalentOver_zero_one :
    ¬ AreNaturallyEquivalentOver (nerveMap ((Functor.const (Fin 2)).obj (0 : Fin 1)))
      (nerveMap ((Functor.const (Fin 1)).obj (0 : Fin 2)))
      (nerveMap ((Functor.const (Fin 1)).obj (1 : Fin 2))) := by
  intro h
  obtain ⟨e, -⟩ := (areNaturallyEquivalentOver_nerveMap_iff _).1 h
  have h1 : (1 : Fin 2) ≤ 0 := leOfHom (e.inv.app 0)
  exact absurd h1 (by decide)

/-- Two different maps over a base that are equivalent over it, with no hypothesis: over the
nerve of `{0 < 1}`, for the projection from the product of `{0 < 1}` with the groupoid of two
isomorphic objects, the two sections at the two objects are different maps with the same
composite to the base, that projection is an inner fibration, and the isomorphism of the two
objects is an equivalence between the sections over the base. -/
theorem exists_ne_areNaturallyEquivalentOver :
    InnerFibration (nerveMap (CategoryTheory.Prod.fst (Fin 2) (Codiscrete Bool))) ∧
      nerveMap (CategoryTheory.Prod.sectL (Fin 2) (Codiscrete.mk false)) ≠
        nerveMap (CategoryTheory.Prod.sectL (Fin 2) (Codiscrete.mk true)) ∧
      AreNaturallyEquivalentOver (nerveMap (CategoryTheory.Prod.fst (Fin 2) (Codiscrete Bool)))
        (nerveMap (CategoryTheory.Prod.sectL (Fin 2) (Codiscrete.mk false)))
        (nerveMap (CategoryTheory.Prod.sectL (Fin 2) (Codiscrete.mk true))) := by
  refine ⟨innerFibration_nerveMap _, fun h => ?_,
    (areNaturallyEquivalentOver_nerveMap_iff _).2 ⟨NatIso.ofComponents
      (fun a => (Iso.refl a).prod (Codiscrete.iso (Codiscrete.mk false) (Codiscrete.mk true)))
      (fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)),
      fun _ => ⟨rfl, rfl⟩⟩⟩
  have h0 := congrArg (fun z => nerveEquiv (z.app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2)))) h
  exact Bool.false_ne_true (congrArg (fun z : Fin 2 × Codiscrete Bool => z.2.as) h0)

/-- The constant maps at the families `(True, False)` and `(False, True)`, from a point to
the category of operators of the truth values, are naturally equivalent: the two families are
isomorphic, by the exchange of their members. -/
theorem areNaturallyEquivalent_const_exchange :
    AreNaturallyEquivalent
      (nerveMap ((Functor.const (Fin 1)).obj (PropFam.of.{0} fun i : Fin 2 => i = 0)))
      (nerveMap ((Functor.const (Fin 1)).obj (PropFam.of.{0} fun i : Fin 2 => i = 1))) := by
  let ex : (PropFam.of.{0} fun i : Fin 2 => i = 0) ≅ PropFam.of.{0} fun i : Fin 2 => i = 1 :=
    { hom := ⟨fun i : Fin 2 => some (Fin.rev i), fun (a b : Fin 2) hab (ha : a = 0) => by
        obtain rfl : Fin.rev a = b := Option.some.inj hab
        subst ha
        exact (rfl : Fin.rev (0 : Fin 2) = 1)⟩
      inv := ⟨fun i : Fin 2 => some (Fin.rev i), fun (a b : Fin 2) hab (ha : a = 1) => by
        obtain rfl : Fin.rev a = b := Option.some.inj hab
        subst ha
        exact (rfl : Fin.rev (1 : Fin 2) = 0)⟩
      hom_inv_id := Subtype.ext (funext fun i : Fin 2 => congrArg some (Fin.rev_rev i))
      inv_hom_id := Subtype.ext (funext fun i : Fin 2 => congrArg some (Fin.rev_rev i)) }
  exact areNaturallyEquivalent_nerveMap ((Functor.const (Fin 1)).mapIso ex)

/-- The constant maps at `(True, False)` and at `(False, True)` have the same image in the
nerve of pointed finite sets. -/
theorem const_exchange_comp_proj :
    nerveMap ((Functor.const (Fin 1)).obj (PropFam.of.{0} fun i : Fin 2 => i = 0)) ≫
        PropFam.proj =
      nerveMap ((Functor.const (Fin 1)).obj (PropFam.of.{0} fun i : Fin 2 => i = 1)) ≫
        PropFam.proj :=
  rfl

/-- The constant maps at `(True, False)` and at `(False, True)` are not equivalent over the
nerve of pointed finite sets: an isomorphism between the two families over the identity of
`⟨2⟩` would make `True` imply `False`.  So the equivalence over a base is finer than the
natural equivalence. -/
theorem not_areNaturallyEquivalentOver_const_exchange :
    ¬ AreNaturallyEquivalentOver PropFam.proj.{0}
      (nerveMap ((Functor.const (Fin 1)).obj (PropFam.of.{0} fun i : Fin 2 => i = 0)))
      (nerveMap ((Functor.const (Fin 1)).obj (PropFam.of.{0} fun i : Fin 2 => i = 1))) := by
  intro h
  obtain ⟨e, he⟩ := (areNaturallyEquivalentOver_nerveMap_iff PropFam.index).1 h
  obtain ⟨h, hm⟩ := he 0
  have h0 : (e.hom.app 0).1 (0 : Fin 2) = some (0 : Fin 2) :=
    (congrFun hm (0 : Fin 2)).trans (FinPtd.eqToHom_apply h (0 : Fin 2))
  have h1 : (0 : Fin 2) = 1 := (e.hom.app 0).2 (0 : Fin 2) (0 : Fin 2) h0 rfl
  exact absurd h1 (by decide)

end Examples

/-! ### Arrows equivalent to an identity arrow -/

section Edges

/-- An invertible edge that lies over a degenerate edge of the base is equivalent, over the
base, to the constant edge at its target: the transformation is the square whose two other
sides are the edge itself and the degenerate edge at its target. -/
theorem areNaturallyEquivalentOver_const_of_isInvertibleEdge (q : D ⟶ S) [InnerFibration q] {x y : D _⦋0⦌}
    (e : Edge x y) (he : IsInvertibleEdge e)
    (hq : yonedaEquiv.symm e.edge ≫ q = SSet.const y ≫ q) :
    AreNaturallyEquivalentOver q (yonedaEquiv.symm e.edge) (SSet.const y) := by
  have hy : (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = y := by
    rw [← stdSimplex_δ_zero_id, δ_naturality_apply]
    exact (congrArg (D.δ 0) (yonedaEquiv.apply_symm_apply e.edge)).trans e.tgt_eq
  refine areNaturallyEquivalentOver_of_transformation (supSquare ≫ yonedaEquiv.symm e.edge) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, ι₀_supSquare, Category.id_comp]
  · rw [← Category.assoc, ι₁_supSquare, const_comp, hy]
  · rw [Category.assoc, hq, const_comp, comp_const, comp_const]
  · exact isInvertibleTransformation_supSquare_comp _
      (isInvertibleEdge_of_edge_eq (f := e) (yonedaEquiv.apply_symm_apply e.edge).symm he)

variable {B E : Type} [SmallCategory B] [SmallCategory E]

/-- For a morphism `f : x ⟶ y` of a category, seen as a functor from `{0 < 1}`, to be
equivalent over a functor `P` to the constant functor at `y` is to be an isomorphism that `P`
sends to an identity: an arrow is equivalent to the identity arrow of its target exactly when
it is invertible. -/
theorem areNaturallyEquivalentOver_mk₁_const_iff (P : B ⥤ E) {x y : B} (f : x ⟶ y) :
    AreNaturallyEquivalentOver (nerveMap P) (nerveMap (ComposableArrows.mk₁ f))
        (nerveMap ((Functor.const (Fin 2)).obj y)) ↔
      IsIso f ∧ ∃ h : P.obj x = P.obj y, P.map f = eqToHom h := by
  rw [areNaturallyEquivalentOver_nerveMap_iff]
  constructor
  · rintro ⟨e, he⟩
    let a : x ⟶ y := e.hom.app 0
    let b : y ⟶ y := e.hom.app 1
    let b' : y ⟶ y := e.inv.app 1
    have hbb' : b ≫ b' = 𝟙 y := e.hom_inv_id_app 1
    have hb'b : b' ≫ b = 𝟙 y := e.inv_hom_id_app 1
    have hn : f ≫ b = a :=
      (e.hom.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).trans (Category.comp_id a)
    have hf : f = a ≫ b' := by
      rw [← hn, Category.assoc, hbb', Category.comp_id]
    have hiso : IsIso a := inferInstanceAs (IsIso (e.hom.app 0))
    have hiso' : IsIso b' := inferInstanceAs (IsIso (e.inv.app 1))
    refine ⟨hf ▸ inferInstance, ?_⟩
    obtain ⟨h0, hm0⟩ := he 0
    obtain ⟨h1, hm1⟩ := he 1
    have h0' : P.obj x = P.obj y := h0
    have h1' : P.obj y = P.obj y := h1
    have hm0' : P.map a = eqToHom h0' := hm0
    have hm1' : P.map b = eqToHom h1' := hm1
    have hinv : P.map b' = eqToHom h1'.symm := by
      have h2 : P.map b' ≫ P.map b = 𝟙 _ := by
        rw [← P.map_comp, hb'b, P.map_id]
      rw [hm1'] at h2
      rw [← cancel_mono (eqToHom h1'), h2, eqToHom_trans, eqToHom_refl]
    refine ⟨h0', ?_⟩
    rw [hf, P.map_comp, hm0', hinv, eqToHom_trans]
  · rintro ⟨hf, h, hP⟩
    refine ⟨NatIso.ofComponents (fun i => match i with
      | 0 => (asIso f : x ≅ y)
      | 1 => (Iso.refl y : y ≅ y)) ?_, ?_⟩
    · intro i j g
      have hij : i ≤ j := leOfHom g
      obtain rfl : g = homOfLE hij := Subsingleton.elim _ _
      match i, j, hij with
      | 0, 0, _ => exact (Category.id_comp f).trans (Category.comp_id f).symm
      | 0, 1, _ => rfl
      | 1, 1, _ => rfl
      | 1, 0, h10 => exact absurd h10 (by decide)
    · intro i
      match i with
      | 0 => exact ⟨h, hP⟩
      | 1 => exact ⟨rfl, P.map_id y⟩

/-- Non-example. In the ordered set `{0 < 1}` the arrow from `0` to `1` is not equivalent to
the identity arrow of `1`: it is not invertible. -/
theorem not_areNaturallyEquivalentOver_mk₁_const :
    ¬ AreNaturallyEquivalentOver (nerveMap ((Functor.const (Fin 2)).obj (0 : Fin 1)))
      (nerveMap (ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide))))
      (nerveMap ((Functor.const (Fin 2)).obj (1 : Fin 2))) := by
  intro h
  obtain ⟨hf, -⟩ := (areNaturallyEquivalentOver_mk₁_const_iff _ _).1 h
  have h1 : (1 : Fin 2) ≤ 0 := leOfHom (inv (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  exact absurd h1 (by decide)

end Edges

end EquivalentOverSanity

end InfinityCat
