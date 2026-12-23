/-
Tests for maps over a base that are equivalent objects of the infinity-category of maps over it.
-/
import Canon.AlgebraicTopology.Quasicategory.EdgeEquivalence.Sanity
import Canon.InfinityCat.EquivalentFunctors.Sanity
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.Lemmas.ComparisonTheorems.EquivalentOver.Relative
import Canon.Lemmas.InfinityCat.Thickening
import Canon.Lemmas.Quasicategory.ShapeIso
import Canon.Lemmas.SSet.FunctorComplexHo
import Canon.FurtherNotions.FunctorsOver

/-!
# Tests for equivalent maps over a base

The component of a morphism `F ⟶ G` of `Fun_S(C, D)` at a vertex `k` of `C` is an edge of the fibre
from `F k` to `G k`.  It is natural in `C`, for nerves of categories it is the component of a
natural transformation, and for a point `C` every edge of the fibre is the component of exactly one
morphism.

Equivalence over `S` relative to `A` is an equivalence relation on the maps from `C` to `D`, kept by
maps between the data.  Equivalent maps agree on `A` and have the same composite with `q`; they are
those joined by a transformation over `S` that is constant on `A` and has components that are
equivalences in the fibres.  If all of `C` is held fixed, only equal maps are equivalent.  For
nerves of categories the notion is a natural isomorphism over the base whose components are
identities on `A`.  Two elements of a group, as arrows of its classifying space, are equivalent
relative to their start, and relative to both end points only if they are equal.

With nothing held fixed, two maps over `S` are equivalent exactly when they are isomorphic in the
homotopy category of `Fun_S(C, D)`, and exactly when a morphism between them has a left and a right
inverse.  It means

* for maps from a point, that two objects of a fibre are equivalent in the fibre;
* for maps to a product `S × K`, with any `S`, that the second components are equivalent in
  `Fun(C, K)`;
* for nerves of categories, that some natural isomorphism lies over the identity.

Over every base with a vertex, also one that is no infinity-category, there are different sections
that are equivalent, and sections with morphisms in both directions that are not.  Two points in
one fibre of the double cover of the classifying space of the group with two elements are
equivalent upstairs and not over the base.
-/

namespace ComparisonTheorems.EquivalentOver.FunctorsOverSanity

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat EquivalenceSanity

variable {A A' C C' D S : SSet.{u}} {i : A ⟶ C} {p : C ⟶ S} {q : D ⟶ S}

/-- The object of `Fun_S(C, D)` given by a map from `C` to `D` over `S`. -/
noncomputable abbrev object (F : C ⟶ D) (hF : F ≫ q = p) : (Export.liftSpace p q) _⦋0⦌ :=
  vertexOfMap F hF

/-! ### Components -/

/-- The component of a morphism of `Fun_S(C, D)` as an edge of `D`. -/
theorem fst_component (h : (Export.liftSpace p q) _⦋1⦌) (k : C _⦋0⦌) :
    (pullback.fst q _).app _ (component h k) =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h.1) := by
  rw [component, ← SSet.yonedaEquiv_comp, pullback.lift_fst]

/-- The component at `k` of a morphism `h` is the value of `h` at the pair of the degenerate edge at
`k` and the edge of `Δ[1]` from `0` to `1`. -/
theorem fst_component_eq_app (h : (Export.liftSpace p q) _⦋1⦌) (k : C _⦋0⦌) :
    (pullback.fst q _).app _ (component h k) =
      h.1.app _ (C.σ 0 k, SSet.yonedaEquiv (𝟙 Δ[1])) := by
  rw [fst_component, SSet.yonedaEquiv_comp]
  exact congrArg (h.1.app _) (Prod.ext (const_app_one (A := Δ[1]) k (SSet.yonedaEquiv (𝟙 _))) rfl)

/-- The component at `k` of a morphism from `F` to `G` is an edge of the fibre from `F k` to
`G k`. -/
theorem ends_component {F G : C ⟶ D} {hF : F ≫ q = p} {hG : G ≫ q = p}
    (h : Edge (object F hF) (object G hG)) (k : C _⦋0⦌) :
    (pullback.fst q _).app _ ((fiber q (p.app _ k)).δ 1 (component h.edge k)) = F.app _ k ∧
      (pullback.fst q _).app _ ((fiber q (p.app _ k)).δ 0 (component h.edge k)) = G.app _ k := by
  have hE := FurtherTheory.ι_comp_edge (hF := hF) (hG := hG) h
  constructor
  · rw [δ_naturality_apply, fst_component, δ_one_component]
    exact congrArg (fun φ => φ.app _ k) hE.1
  · rw [δ_naturality_apply, fst_component, δ_zero_component]
    exact congrArg (fun φ => φ.app _ k) hE.2

/-- Restriction along a map `v : C' ⟶ C` keeps the components. -/
theorem component_restrict (v : C' ⟶ C) (h : (Export.liftSpace p q) _⦋1⦌) (k : C' _⦋0⦌) :
    (pullback.fst q _).app _ (component ((Export.liftSpace.restrict v p q).app _ h) k) =
      (pullback.fst q _).app _ (component h (v.app _ k)) := by
  rw [fst_component, fst_component]
  refine congrArg SSet.yonedaEquiv ((lift_whiskerRight_assoc _ _ _ _).trans ?_)
  rw [const_comp]

/-- Every edge of the fibre over `s` is the component of exactly one morphism between maps over `S`
from a point that lies at `s`. -/
theorem bijective_component_point (q : D ⟶ S) (s : S _⦋0⦌) :
    Function.Bijective fun h : (Export.liftSpace (SSet.const s : Δ[0] ⟶ S) q) _⦋1⦌ =>
      component h (stdSimplex.obj₀Equiv.symm 0) := by
  have hp : snd Δ[0] Δ[1] ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  refine ⟨fun h h' hh => Subtype.ext ?_, fun x => ?_⟩
  · have := congrArg ((pullback.fst q _).app _) hh
    rw [fst_component, fst_component] at this
    have := snd Δ[0] Δ[1] ≫= SSet.yonedaEquiv.injective this
    rwa [reassoc_of% hp, reassoc_of% hp] at this
  · refine ⟨⟨snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm x ≫ pullback.fst _ _, ?_⟩, ?_⟩
    · rw [Category.assoc, Category.assoc, pullback.condition, comp_const, comp_const, comp_const,
        comp_const]
      exact congrArg SSet.const (SSet.const_app_vertex s _)
    · refine SSet.yonedaEquiv.symm.injective
        (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (fst_component _ _).trans (congrArg SSet.yonedaEquiv (lift_snd_assoc _ _ _))

/-- For nerves of categories the component at an object `a` of the morphism given by a natural
transformation `α` over the base is the morphism `α a`. -/
theorem fst_component_nerveHomotopy {A B E : Type u} [Category.{v} A] [Category.{v} B]
    [Category.{v} E] (P : B ⥤ E) {F G : A ⥤ B} (α : F ⟶ G)
    (hα : nerveHomotopy α ≫ nerveMap P = fst _ _ ≫ nerveMap (F ⋙ P)) (a : A) :
    (pullback.fst (nerveMap P) _).app _
        (component (p := nerveMap (F ⋙ P)) ⟨nerveHomotopy α, hα⟩ (nerveEquiv.symm a)) =
      ComposableArrows.mk₁ (α.app a) :=
  (fst_component _ _).trans (component_nerveHomotopy α a)

/-! ### Equivalent maps over a base, relative to a simplicial set -/

/-- The second form of the notion: for an inner fibration `q`, two maps `F` and `G` are equivalent
over `S` relative to `A` exactly when some map `h : C ⊗ Δ[1] ⟶ D` restricts to `F` at `0` and to `G`
at `1`, is constant in `S` and on `A`, and restricts to an equivalence in the fibre on `{k} × Δ[1]`,
for every vertex `k` of `C`. -/
theorem areEquivalentOver_iff_transformation [InnerFibration q] {F G : C ⟶ D} :
    AreEquivalentOver i q F G ↔
      ∃ h : C ⊗ Δ[1] ⟶ D, ι₀ ≫ h = F ∧ ι₁ ≫ h = G ∧ h ≫ q = fst C Δ[1] ≫ F ≫ q ∧
        i ▷ Δ[1] ≫ h = fst A Δ[1] ≫ i ≫ F ∧
        ∀ k : C _⦋0⦌, ∃ e : (fibre q ((F ≫ q).app _ k) : SSet.{u}) _⦋1⦌,
          e.1 = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) ∧
            IsInvertibleEdge (Edge.mk' e) :=
  areEquivalentOver_iff_exists_transformation

/-- It suffices that the components are invertible in `D`. -/
theorem areEquivalentOver_iff_invertibleTransformation [InnerFibration q] {F G : C ⟶ D} :
    AreEquivalentOver i q F G ↔
      ∃ h : C ⊗ Δ[1] ⟶ D, ι₀ ≫ h = F ∧ ι₁ ≫ h = G ∧ h ≫ q = fst C Δ[1] ≫ F ≫ q ∧
        i ▷ Δ[1] ≫ h = fst A Δ[1] ≫ i ≫ F ∧ IsInvertibleTransformation h := by
  rw [areEquivalentOver_iff_exists_transformation]
  exact exists_congr fun h => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun hq => and_congr_right fun _ => forall_congr' fun k =>
      ⟨fun ⟨e, he, hi⟩ => InfinityCat.isInvertibleEdge_of_edge_eq
        (f := (Edge.mk' e).map (fibre q _).ι) he (hi.map _),
        fun hk => exists_invertible_fibre_edge hk (app_component_eq hq k)⟩

/-- Maps that are equivalent over `S` relative to `A` agree on `A` and have the same composite with
`q`. -/
theorem comp_eq_of_areEquivalentOver [InnerFibration q] {F G : C ⟶ D}
    (h : AreEquivalentOver i q F G) : i ≫ F = i ≫ G ∧ F ≫ q = G ≫ q := by
  obtain ⟨h, -, rfl, hq, hi, -⟩ := areEquivalentOver_iff_invertibleTransformation.1 h
  rw [← ι₁_comp_assoc, hi, Category.assoc, hq, ι₁_fst_assoc, ι₁_fst_assoc]
  exact ⟨rfl, rfl⟩

/-- Maps between the data keep the equivalence: restriction along `c : C' ⟶ C` and composition with
a map `d : D ⟶ D'` over `s : S ⟶ S'`. -/
theorem areEquivalentOver_map {D' S' : SSet.{u}} {i' : A' ⟶ C'} {q' : D' ⟶ S'} [InnerFibration q]
    [InnerFibration q'] {F G : C ⟶ D} (j : A' ⟶ A) (c : C' ⟶ C) (hc : i' ≫ c = j ≫ i) (d : D ⟶ D')
    (s : S ⟶ S') (hd : d ≫ q' = q ≫ s) (H : AreEquivalentOver i q F G) :
    AreEquivalentOver i' q' (c ≫ F ≫ d) (c ≫ G ≫ d) := by
  obtain ⟨h, rfl, rfl, hq, hi, hh⟩ := areEquivalentOver_iff_invertibleTransformation.1 H
  refine areEquivalentOver_iff_invertibleTransformation.2 ⟨c ▷ Δ[1] ≫ h ≫ d, ?_, ?_, ?_, ?_,
    fun k => InfinityCat.isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map d) rfl
      ((hh.restrict c k).map d)⟩
  · rw [ι₀_comp_assoc, Category.assoc]
  · rw [ι₁_comp_assoc, Category.assoc]
  · rw [Category.assoc, Category.assoc, hd, reassoc_of% hq, whiskerRight_fst_assoc]
    simp only [Category.assoc, hd]
  · rw [← comp_whiskerRight_assoc, hc, comp_whiskerRight_assoc, reassoc_of% hi,
      whiskerRight_fst_assoc, reassoc_of% hc]
    simp only [Category.assoc]

/-- The vertex over which an object of a fibre lies. -/
theorem app_fst_fiber {X Y : SSet.{u}} (f : X ⟶ Y) {v : Y _⦋0⦌} (x : (fiber f v) _⦋0⦌) :
    f.app _ ((pullback.fst f (SSet.const v)).app _ x) = v := by
  rw [← NatTrans.comp_app_apply, pullback.condition]
  exact SSet.const_app_vertex v _

/-- Two objects of an infinity-category are joined by an equivalence exactly when they are
isomorphic in its homotopy category. -/
theorem exists_isEquivalence_iff_vertexIso {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌} :
    (∃ h : Edge x y, h.IsEquivalence) ↔ X.VertexIso x y := by
  refine ⟨fun ⟨h, hh⟩ => ⟨@asIso _ _ _ _ _ hh⟩, fun ⟨e⟩ => ?_⟩
  obtain ⟨h, hh⟩ := TwoCells.exists_homMk_eq (x := x) (y := y) e.hom
  refine ⟨h, ?_⟩
  rw [Edge.IsEquivalence, hh]
  exact inferInstanceAs (IsIso e.hom)

/-- Two maps are equivalent over `S` relative to `A` exactly when they are isomorphic objects of the
homotopy category of one fibre of `D ^ C ⟶ D ^ A ×_{S ^ A} S ^ C`. -/
theorem areEquivalentOver_iff_vertexIso [InnerFibration q] {F G : C ⟶ D} :
    AreEquivalentOver i q F G ↔
      ∃ (v : _) (x y : (fiber (restrictCompose i q) v) _⦋0⦌),
        (pullback.fst (restrictCompose i q) _).app _ x = diagramVertex F ∧
          (pullback.fst (restrictCompose i q) _).app _ y = diagramVertex G ∧
            (fiber (restrictCompose i q) v).VertexIso x y := by
  refine exists_congr fun v => exists_congr fun x => exists_congr fun y => ?_
  rw [← exists_isEquivalence_iff_vertexIso]
  exact ⟨fun ⟨h, hx, hy, hh⟩ => ⟨hx, hy, h, hh⟩, fun ⟨hx, hy, h, hh⟩ => ⟨h, hx, hy, hh⟩⟩

/-- Every vertex is an object of the fibre over its image. -/
theorem exists_fiber_vertex {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    ∃ y : (fiber f (f.app _ x)) _⦋0⦌, (pullback.fst f _).app _ y = x := by
  refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm x) (𝟙 _) ?_), ?_⟩
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, Category.id_comp]
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- Being equivalent over `S` relative to `A` is an equivalence relation on the maps. -/
theorem equivalence_areEquivalentOver (i : A ⟶ C) (q : D ⟶ S) [InnerFibration q] :
    Equivalence (AreEquivalentOver i q) where
  refl F := by
    obtain ⟨x, hx⟩ := exists_fiber_vertex (restrictCompose i q) (diagramVertex F)
    exact areEquivalentOver_iff_vertexIso.2 ⟨_, x, x, hx, hx, ⟨Iso.refl _⟩⟩
  symm h := by
    obtain ⟨v, x, y, hx, hy, ⟨e⟩⟩ := areEquivalentOver_iff_vertexIso.1 h
    exact areEquivalentOver_iff_vertexIso.2 ⟨v, y, x, hy, hx, ⟨e.symm⟩⟩
  trans h h' := by
    obtain ⟨v, x, y, hx, hy, ⟨e⟩⟩ := areEquivalentOver_iff_vertexIso.1 h
    obtain ⟨v', x', y', hx', hy', ⟨e'⟩⟩ := areEquivalentOver_iff_vertexIso.1 h'
    obtain rfl : v' = v := by rw [← app_fst_fiber _ x', hx', ← hy, app_fst_fiber]
    obtain rfl : x' = y := by
      refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_
        (stdSimplex.isTerminalObj₀.hom_ext _ _))
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hx', hy]
    exact areEquivalentOver_iff_vertexIso.2 ⟨v', x, y', hx, hy', ⟨e ≪≫ e'⟩⟩

/-- Maps that are equivalent over `S`, relative to any `A`, are naturally equivalent: they are
equivalent objects of `Fun(C, D)`. -/
theorem areEquivalentFunctors_of_areEquivalentOver [InnerFibration q] {F G : C ⟶ D}
    (h : AreEquivalentOver i q F G) : AreEquivalentFunctors F G := by
  obtain ⟨v, x, y, hx, hy, e⟩ := areEquivalentOver_iff_vertexIso.1 h
  have key := nonempty_hoIso_map (pullback.fst (restrictCompose i q) (SSet.const v)) e
  rwa [hx, hy] at key

/-- With all of `C` held fixed, only equal maps are equivalent. -/
theorem areEquivalentOver_id_iff [InnerFibration q] {F G : C ⟶ D} :
    AreEquivalentOver (𝟙 C) q F G ↔ F = G := by
  refine ⟨fun h => ?_, fun h => h ▸ (equivalence_areEquivalentOver _ q).refl F⟩
  simpa using (comp_eq_of_areEquivalentOver h).1

section Nerve

variable {K A B E : Type u} [Category.{v} K] [Category.{v} A] [Category.{v} B] [Category.{v} E]

/-- An arrow of a category that is a degenerate edge of the nerve is an identity. -/
theorem eq_eqToHom_of_degenerate {x y : B} {f : x ⟶ y} (z : (nerve B) _⦋0⦌)
    (h : ComposableArrows.mk₁ f = (nerve B).σ 0 z) : ∃ h : x = y, f = eqToHom h := by
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective z
  rw [show nerveEquiv.symm b = ComposableArrows.mk₀ b from rfl, nerve.σ₀_mk₀_eq] at h
  obtain ⟨h₁, h₂, h₃⟩ := (mk₁_eq_mk₁_iff _ _).1 h
  exact ⟨h₁.trans h₂.symm, by simpa using h₃⟩

/-- The map of a natural transformation whose components are identities is constant. -/
theorem nerveHomotopy_of_components {F G : A ⥤ B} {α : F ⟶ G}
    (h : ∀ a, ∃ h : F.obj a = G.obj a, α.app a = eqToHom h) :
    nerveHomotopy α = fst _ _ ≫ nerveMap F := by
  choose ho hm using h
  have hFG : F = G := by
    refine CategoryTheory.Functor.ext ho fun a a' f => ?_
    have := α.naturality f
    rw [hm, hm] at this
    rw [← Category.assoc, ← this, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← EquivalentOverSanity.nerveHomotopy_eqToHom hFG]
  congr 1
  ext a
  rw [eqToHom_app, hm]

/-- For nerves of categories and functors `I : K ⥤ A` and `P : B ⥤ E`, two functors from `A` to `B`
are equivalent over `E` relative to `K` exactly when some natural isomorphism between them has
components that `P` sends to identities and that are identities on the image of `I`. -/
theorem areEquivalentOver_nerveMap_relative_iff (I : K ⥤ A) (P : B ⥤ E) {F G : A ⥤ B} :
    haveI := innerFibration_nerveMap P
    AreEquivalentOver (nerveMap I) (nerveMap P) (nerveMap F) (nerveMap G) ↔
      ∃ e : F ≅ G, (∀ a, ∃ h : P.obj (F.obj a) = P.obj (G.obj a),
          P.map (e.hom.app a) = eqToHom h) ∧
        ∀ k, ∃ h : F.obj (I.obj k) = G.obj (I.obj k), e.hom.app (I.obj k) = eqToHom h := by
  have := innerFibration_nerveMap P
  rw [areEquivalentOver_iff_invertibleTransformation]
  constructor
  · rintro ⟨h, h₀, h₁, hq, hi, hh⟩
    obtain ⟨α, hα⟩ := exists_natTrans_of_homotopy h h₀ h₁
    have : ∀ a, IsIso (α.app a) := fun a => (isInvertibleEdge_nerve_iff _).1
      (InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := nerve.edgeMk (α.app a))
        (hα a) (hh (nerveEquiv.symm a)))
    have : IsIso α := NatIso.isIso_of_isIso_app α
    refine ⟨asIso α, fun a => ?_, fun k => ?_⟩
    · refine eq_eqToHom_of_degenerate _ (Eq.trans ?_ (component_fst_comp
        (nerveMap F ≫ nerveMap P) (nerveEquiv.symm a)))
      rw [← hq]
      exact (nerveMap_app_mk₁ P _).symm.trans (congrArg ((nerveMap P).app _) (hα a)).symm
    · refine eq_eqToHom_of_degenerate _ (Eq.trans ?_ (component_fst_comp
        (nerveMap I ≫ nerveMap F) (nerveEquiv.symm k)))
      rw [← hi, lift_whiskerRight_assoc]
      refine (hα (I.obj k)).symm.trans (congrArg (fun φ => SSet.yonedaEquiv (lift φ (𝟙 _) ≫ h)) ?_)
      have hk : nerveEquiv.symm (I.obj k) = (nerveMap I).app (op ⦋0⦌) (nerveEquiv.symm k) :=
        ComposableArrows.ext₀ rfl
      exact (congrArg SSet.const hk).trans (const_comp _ _).symm
  · rintro ⟨e, he, hk⟩
    refine ⟨nerveHomotopy e.hom, ι₀_nerveHomotopy _, ι₁_nerveHomotopy _, ?_, ?_, fun k => ?_⟩
    · rw [nerveHomotopy_comp_nerveMap_eq_whiskerRight]
      exact nerveHomotopy_of_components he
    · rw [whiskerRight_nerveMap_comp_nerveHomotopy]
      exact nerveHomotopy_of_components hk
    · obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective k
      exact InfinityCat.isInvertibleEdge_of_edge_eq (f := nerve.edgeMk (e.hom.app j))
        (component_nerveHomotopy e.hom j).symm ((isInvertibleEdge_nerve_iff _).2 inferInstance)

end Nerve

/-! ### Equivalent maps over a base, with nothing held fixed -/

section Equivalent

/-- For an inner fibration the maps over the base form an infinity-category. -/
theorem quasicategory_liftSpace [InnerFibration q] : Quasicategory (Export.liftSpace p q) :=
  FurtherTheory.quasicategory_mapOver p q

attribute [local instance] quasicategory_liftSpace

/-- With nothing held fixed, two maps over `S` are equivalent exactly when some morphism between
them is an equivalence of the infinity-category `Fun_S(C, D)`. -/
theorem areEquivalentOver_iff_exists_edge [InnerFibration q] {F G : C ⟶ D} (hF : F ≫ q = p)
    (hG : G ≫ q = p) :
    AreEquivalentOver (⊥ : C.Subcomplex).ι q F G ↔
      ∃ h : Edge (object F hF) (object G hG), h.IsEquivalence := by
  refine areEquivalentOver_bot_iff.trans
    ((areNaturallyEquivalentOver_iff_exists_edge hF hG).trans (exists_congr fun h => ?_))
  exact (SSet.EdgeEquivalenceSanity.isEquivalence_iff_isInvertibleEdge
    (X := Export.liftSpace p q) h).2.symm

/-- Two maps over `S` are equivalent exactly when some morphism `h` between them has a right inverse
`g` and a left inverse `l`: triangles of `Fun_S(C, D)` exhibit the identity of the first map as a
composite of `h` and `g` and the identity of the second one as a composite of `l` and `h`. -/
theorem areEquivalentOver_iff_exists_triangles [InnerFibration q] {F G : C ⟶ D} (hF : F ≫ q = p)
    (hG : G ≫ q = p) :
    AreEquivalentOver (⊥ : C.Subcomplex).ι q F G ↔
      ∃ (h : Edge (object F hF) (object G hG)) (g l : Edge (object G hG) (object F hF)),
        Nonempty (Edge.CompStruct h g (Edge.id _)) ∧ Nonempty (Edge.CompStruct l h (Edge.id _)) :=
  (areEquivalentOver_iff_exists_edge hF hG).trans
    (exists_congr fun h => (SSet.EdgeEquivalenceSanity.isEquivalence_iff_isInvertibleEdge h).2)

/-- Two maps over `S` are equivalent exactly when they are isomorphic objects of the homotopy
category of `Fun_S(C, D)`. -/
theorem areEquivalentOver_bot_iff_vertexIso [InnerFibration q] {F G : C ⟶ D} (hF : F ≫ q = p)
    (hG : G ≫ q = p) :
    AreEquivalentOver (⊥ : C.Subcomplex).ι q F G ↔
      (Export.liftSpace p q).VertexIso (object F hF) (object G hG) :=
  (areEquivalentOver_iff_exists_edge hF hG).trans exists_isEquivalence_iff_vertexIso

/-- For nerves of categories and a functor `P`, two functors with the same composite with `P` are
equivalent over the base exactly when some natural isomorphism between them has components that `P`
sends to identities. -/
theorem areEquivalentOver_nerveMap_iff {A B E : Type u} [Category.{v} A] [Category.{v} B]
    [Category.{v} E] (P : B ⥤ E) {F G : A ⥤ B} :
    haveI := innerFibration_nerveMap P
    AreEquivalentOver (⊥ : (nerve A).Subcomplex).ι (nerveMap P) (nerveMap F) (nerveMap G) ↔
      ∃ e : F ≅ G, ∀ a, ∃ h : P.obj (F.obj a) = P.obj (G.obj a),
        P.map (e.hom.app a) = eqToHom h := by
  have := innerFibration_nerveMap P
  exact areEquivalentOver_bot_iff.trans
    (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff P)

/-! ### Maps from a point -/

section Point

/-- The map from a point to `D` at a vertex of the fibre over `s`, as a map over `S`. -/
theorem const_fst_comp (s : S _⦋0⦌) (x : (fiber q s) _⦋0⦌) :
    (SSet.const ((pullback.fst q _).app _ x) : Δ[0] ⟶ D) ≫ q = SSet.const s := by
  rw [const_comp, ← NatTrans.comp_app_apply, pullback.condition]
  exact congrArg SSet.const (SSet.const_app_vertex s _)

/-- Restriction to the point, from the maps over `S` from a point that lies at `s` to the fibre. -/
noncomputable def toFiber (q : D ⟶ S) (s : S _⦋0⦌) :
    mapOver (SSet.const s : Δ[0] ⟶ S) q ⟶ fiber q s :=
  pullback.lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ mapOver.ev _ q)
    (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, mapOver.ev_comp, lift_fst_assoc, const_comp, comp_const,
        SSet.const_app_vertex])

/-- The maps over `S` from a point that lies at `s`, with values in the fibre over `s`. -/
noncomputable def ofFiber (q : D ⟶ S) (s : S _⦋0⦌) :
    fiber q s ⟶ mapOver (SSet.const s : Δ[0] ⟶ S) q :=
  mapOver.curry _ q (snd Δ[0] _ ≫ pullback.fst q (SSet.const s)) (by
    rw [Category.assoc, pullback.condition, comp_const, comp_const, comp_const])

/-- The value at the point of the map with a given value is the value. -/
theorem ofFiber_toFiber (q : D ⟶ S) (s : S _⦋0⦌) : ofFiber q s ≫ toFiber q s = 𝟙 _ := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (ofFiber q s) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ Δ[0] ◁ ofFiber q s := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [Category.assoc, toFiber, pullback.lift_fst, comp_lift_assoc, comp_const, Category.comp_id, h,
    Category.assoc, ofFiber, mapOver.whiskerLeft_curry_ev, lift_snd_assoc, Category.id_comp]

/-- A vertex of the fibre as an object of the maps over `S`. -/
theorem ofFiber_app (q : D ⟶ S) (s : S _⦋0⦌) (z : (fiber q s) _⦋0⦌) :
    (ofFiber q s).app _ z =
      object (SSet.const ((pullback.fst q _).app _ z)) (const_fst_comp s z) := by
  refine Subtype.ext ?_
  change Δ[0] ◁ SSet.yonedaEquiv.symm z ≫ snd Δ[0] _ ≫ pullback.fst q _ = fst Δ[0] Δ[0] ≫ _
  rw [whiskerLeft_snd_assoc, yonedaEquiv_symm_zero, const_comp, comp_const, comp_const]

/-- For maps from a point, equivalence over `S` is equivalence in the fibre: two objects of the
fibre over `s`, as maps from a point that lies at `s`, are equivalent over `S` exactly when they
are equivalent in the fibre. -/
theorem areEquivalentOver_point_iff [InnerFibration q] (s : S _⦋0⦌) (x y : (fiber q s) _⦋0⦌) :
    AreEquivalentOver (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι q
        (SSet.const ((pullback.fst q _).app _ x)) (SSet.const ((pullback.fst q _).app _ y)) ↔
      (fiber q s).VertexIso x y := by
  refine (areEquivalentOver_bot_iff_vertexIso (const_fst_comp s x) (const_fst_comp s y)).trans ?_
  have h := @nonempty_hoIso_map _ _ (ofFiber q s) x y
  have h' := @nonempty_hoIso_map _ _ (toFiber q s) ((ofFiber q s).app _ x) ((ofFiber q s).app _ y)
  have hz (z : (fiber q s) _⦋0⦌) : (toFiber q s).app _
      (object (SSet.const ((pullback.fst q _).app _ z)) (const_fst_comp s z)) = z := by
    rw [← ofFiber_app, ← NatTrans.comp_app_apply, ofFiber_toFiber]
    rfl
  rw [ofFiber_app, ofFiber_app] at h h'
  rw [hz, hz] at h'
  exact ⟨h', h⟩

end Point

/-! ### Maps to a product -/

section Product

variable {K : SSet.{u}}

/-- A vertex of `Fun(C, K)` gives a map over `S` to `S × K`. -/
theorem curry_lift_diagramVertex (p : C ⟶ S) (f : C ⟶ K) :
    (mapOver.curry p (fst S K) (lift (fst C _ ≫ p) (MonoidalClosed.uncurry (𝟙 ((ihom C).obj K))))
      (lift_fst _ _)).app _ (diagramVertex f) = object (lift p f) (lift_fst _ _) := by
  refine Subtype.ext ?_
  change C ◁ SSet.yonedaEquiv.symm (diagramVertex f) ≫ lift _ _ = fst C Δ[0] ≫ lift p f
  rw [diagramVertex, Equiv.symm_apply_apply, comp_lift, comp_lift, whiskerLeft_fst_assoc,
    ← MonoidalClosed.uncurry_natural_left, Category.comp_id, MonoidalClosed.uncurry_curry]

/-- Over any base `S`, the maps to a product `S × K` with an infinity-category `K` are equivalent
over `S` exactly when their second components are equivalent objects of `Fun(C, K)`. -/
theorem areEquivalentOver_fst_iff [Quasicategory K] (p : C ⟶ S) (f g : C ⟶ K) :
    haveI := innerFibration_fst S K
    AreEquivalentOver (⊥ : C.Subcomplex).ι (fst S K) (lift p f) (lift p g) ↔
      AreEquivalentFunctors f g := by
  have := innerFibration_fst S K
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key := EquivalentFunctorsTests.areEquivalentFunctors_comp
      (areEquivalentFunctors_of_areEquivalentOver h) (𝟙 C) (snd S K)
    simpa using key
  · have key := nonempty_hoIso_map (mapOver.curry p (fst S K)
      (lift (fst C _ ≫ p) (MonoidalClosed.uncurry (𝟙 ((ihom C).obj K)))) (lift_fst _ _)) h
    rw [curry_lift_diagramVertex, curry_lift_diagramVertex] at key
    exact (areEquivalentOver_bot_iff_vertexIso _ _).2 key

/-- The section of `S × K ⟶ S` that is constant at a vertex `x` of `K`. -/
abbrev constantSection (S : SSet.{u}) (x : K _⦋0⦌) : S ⟶ S ⊗ K := lift (𝟙 S) (SSet.const x)

/-- The constant section as an object of `Fun_S(S, S × K)`. -/
noncomputable abbrev constantObject (S : SSet.{u}) (x : K _⦋0⦌) :
    (Export.liftSpace (𝟙 S) (fst S K)) _⦋0⦌ :=
  object (constantSection S x) (lift_fst _ _)

/-- A morphism `x ⟶ y` of `K` gives a morphism between the constant sections at `x` and `y`. -/
theorem nonempty_edge_constantObject (S : SSet.{u}) {x y : K _⦋0⦌} (e : Edge x y) :
    Nonempty (Edge (constantObject S x) (constantObject S y)) := by
  have key (i : Fin 2) (z : K _⦋0⦌) (hz : K.δ i e.edge = z) :
      S ◁ stdSimplex.δ i ≫ lift (fst _ _ ≫ 𝟙 S) (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) =
        fst S Δ[0] ≫ constantSection S z := by
    rw [comp_lift, comp_lift, whiskerLeft_fst_assoc, whiskerLeft_snd_assoc,
      δ_comp_yonedaEquiv_symm, hz, yonedaEquiv_symm_zero, comp_const, comp_const]
  exact ⟨Edge.mk ⟨lift (fst _ _ ≫ 𝟙 S) (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge), lift_fst _ _⟩
    (Subtype.ext (key 1 x e.src_eq)) (Subtype.ext (key 0 y e.tgt_eq))⟩

/-- Over any base `S` with a vertex, the constant sections at two objects of an infinity-category
`K` are equivalent over `S` exactly when the two objects are equivalent. -/
theorem areEquivalentOver_constantSection_iff [Quasicategory K] (s : S _⦋0⦌) (x y : K _⦋0⦌) :
    haveI := innerFibration_fst S K
    AreEquivalentOver (⊥ : S.Subcomplex).ι (fst S K) (constantSection S x) (constantSection S y) ↔
      K.VertexIso x y := by
  rw [areEquivalentOver_fst_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key := EquivalentFunctorsTests.areEquivalentFunctors_app h s
    rwa [SSet.const_app_vertex, SSet.const_app_vertex] at key
  · have key := nonempty_hoIso_map (MonoidalClosed.curry (snd S K)) h
    have hc (z : K _⦋0⦌) : (MonoidalClosed.curry (snd S K)).app _ z =
        diagramVertex (SSet.const z) := by
      rw [diagramVertex, ← Equiv.apply_symm_apply SSet.yonedaEquiv z, ← SSet.yonedaEquiv_comp,
        ← MonoidalClosed.curry_natural_left, whiskerLeft_snd, Equiv.apply_symm_apply,
        yonedaEquiv_symm_zero, comp_const, comp_const]
    rwa [hc, hc] at key

end Product

/-! ### Examples -/

section Examples

/-- An object of a category as a vertex of its nerve. -/
abbrev vertex {K : Type u} [SmallCategory K] (x : K) : (nerve K) _⦋0⦌ := nerveEquiv.symm x

/-- Two objects of a category are equivalent in its nerve exactly when they are isomorphic. -/
theorem vertexIso_nerve_iff {K : Type u} [SmallCategory K] (x y : K) :
    (nerve K).VertexIso (vertex x) (vertex y) ↔ Nonempty (x ≅ y) := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨h, hh⟩ := TwoCells.exists_homMk_eq (E := nerve K) (x := vertex x) (y := vertex y) e.hom
    have : h.IsEquivalence := by
      rw [Edge.IsEquivalence, hh]
      exact inferInstanceAs (IsIso e.hom)
    exact ⟨@asIso _ _ _ _ _ (EdgeEquivalenceSanity.isIso_homEquiv_of_isEquivalence this)⟩
  · rintro ⟨e⟩
    exact ⟨@asIso _ _ _ _ _ (EdgeEquivalenceSanity.isEquivalence_edgeMk_of_isIso e.hom)⟩

/-- Over any base `S` with a vertex, the sections of `S × J ⟶ S` at the two objects of the groupoid
`J` of two isomorphic objects are different and equivalent over `S`. -/
theorem areEquivalentOver_codiscrete (S : SSet.{0}) (s : S _⦋0⦌) :
    haveI := innerFibration_fst S (nerve (Codiscrete Bool))
    constantSection S (vertex (Codiscrete.mk false)) ≠
        constantSection S (vertex (Codiscrete.mk true)) ∧
      AreEquivalentOver (⊥ : S.Subcomplex).ι (fst S (nerve (Codiscrete Bool)))
        (constantSection S (vertex (Codiscrete.mk false)))
        (constantSection S (vertex (Codiscrete.mk true))) := by
  refine ⟨fun h => ?_, (areEquivalentOver_constantSection_iff s _ _).2
    ((vertexIso_nerve_iff _ _).2 ⟨Codiscrete.iso _ _⟩)⟩
  have key : vertex (Codiscrete.mk false) = vertex (Codiscrete.mk true) := by
    have h' := NatTrans.congr_app (h =≫ snd _ _) (op ⦋0⦌)
    rw [lift_snd, lift_snd] at h'
    exact (SSet.const_app_vertex _ s).symm.trans
      ((ConcreteCategory.congr_hom h' s).trans (SSet.const_app_vertex _ s))
  exact Bool.false_ne_true (congrArg Codiscrete.as (nerveEquiv.symm.injective key))

/-- Over any base `S` with a vertex, the sections of `S × Δ[1] ⟶ S` at `0` and at `1` are joined by
a morphism and are not equivalent over `S`. -/
theorem not_areEquivalentOver_zero_one (S : SSet.{0}) (s : S _⦋0⦌) :
    haveI := innerFibration_fst S (nerve (Fin 2))
    Nonempty (Edge (constantObject S (vertex (0 : Fin 2)))
        (constantObject S (vertex (1 : Fin 2)))) ∧
      ¬ AreEquivalentOver (⊥ : S.Subcomplex).ι (fst S (nerve (Fin 2)))
        (constantSection S (vertex (0 : Fin 2))) (constantSection S (vertex (1 : Fin 2))) := by
  refine ⟨nonempty_edge_constantObject _ (nerve.edgeMk (homOfLE (by decide))), fun h => ?_⟩
  obtain ⟨e⟩ := (vertexIso_nerve_iff _ _).1 ((areEquivalentOver_constantSection_iff s _ _).1 h)
  exact absurd (leOfHom e.inv) (by decide)

/-- Morphisms in both directions do not suffice: over any base `S` with a vertex, the sections of
`S × K ⟶ S` at the objects `[0]` and `[1]` of the nerve `K` of the simplex category are not
equivalent over `S`. -/
theorem not_areEquivalentOver_simplexCategory (S : SSet.{0}) (s : S _⦋0⦌) :
    haveI := innerFibration_fst S (nerve SimplexCategory)
    Nonempty (Edge (constantObject S (vertex ⦋0⦌)) (constantObject S (vertex ⦋1⦌))) ∧
      Nonempty (Edge (constantObject S (vertex ⦋1⦌)) (constantObject S (vertex ⦋0⦌))) ∧
      ¬ AreEquivalentOver (⊥ : S.Subcomplex).ι (fst S (nerve SimplexCategory))
        (constantSection S (vertex ⦋0⦌)) (constantSection S (vertex ⦋1⦌)) := by
  refine ⟨nonempty_edge_constantObject _ (nerve.edgeMk (SimplexCategory.δ 0)),
    nonempty_edge_constantObject _ (nerve.edgeMk (SimplexCategory.σ 0)), fun h => ?_⟩
  obtain ⟨e⟩ := (vertexIso_nerve_iff _ _).1 ((areEquivalentOver_constantSection_iff s _ _).1 h)
  exact absurd (SimplexCategory.len_eq_of_isIso e.hom) (by decide)

/-- The double cover of the classifying space of the group with two elements, before taking nerves:
the functor from the groupoid on the two elements with exactly one morphism between any two of them
that takes the morphism from `a` to `b` to `b - a`. -/
def doubleCover : Codiscrete (ZMod 2) ⥤ SingleObj (Multiplicative (ZMod 2)) where
  obj _ := SingleObj.star _
  map {a b} _ := Multiplicative.ofAdd (b.as - a.as)
  map_id a := congrArg Multiplicative.ofAdd (sub_self a.as)
  map_comp {a b c} _ _ := congrArg Multiplicative.ofAdd (sub_add_sub_cancel c.as b.as a.as).symm

/-- A point of the double cover. -/
abbrev coverPoint (a : ZMod 2) : Fin 1 ⥤ Codiscrete (ZMod 2) :=
  (Functor.const _).obj (Codiscrete.mk a)

/-- Equivalence over the base is finer than natural equivalence: the two points of the double cover
of the classifying space of the group with two elements that lie over the same point are joined by
an equivalence upstairs, and are not equivalent over the base. -/
theorem not_areEquivalentOver_doubleCover :
    haveI := innerFibration_nerveMap doubleCover
    nerveMap (coverPoint 0 ⋙ doubleCover) = nerveMap (coverPoint 1 ⋙ doubleCover) ∧
      AreEquivalentFunctors (nerveMap (coverPoint 0)) (nerveMap (coverPoint 1)) ∧
        ¬ AreEquivalentOver (⊥ : (nerve (Fin 1)).Subcomplex).ι (nerveMap doubleCover)
          (nerveMap (coverPoint 0)) (nerveMap (coverPoint 1)) := by
  refine ⟨congrArg nerveMap (Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq
    (congrArg Multiplicative.ofAdd ((sub_self (0 : ZMod 2)).trans (sub_self (1 : ZMod 2)).symm))),
    (EquivalentFunctorsTests.areEquivalentFunctors_nerveMap_iff _ _).2
    ⟨(Functor.const _).mapIso (Codiscrete.iso _ _)⟩, fun h => ?_⟩
  obtain ⟨e, he⟩ := (areEquivalentOver_nerveMap_iff _).1 h
  obtain ⟨h₀, h₁⟩ := he 0
  have : Multiplicative.ofAdd (1 - 0 : ZMod 2) = 1 := h₁
  exact absurd this (by decide)

end Examples

section EndPoints

variable {G : Type} [Group G]

/-- An element of a group as an arrow of its classifying space. -/
abbrev groupArrow (a : G) : Fin 2 ⥤ SingleObj G :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) a

/-- What is held fixed matters: two elements `a` and `b` of a group, as arrows of its classifying
space, are always equivalent relative to their start, and relative to both end points only if they
are equal. -/
theorem areEquivalentOver_groupArrow_iff (a b : G) :
    haveI := innerFibration_nerveMap ((Functor.const (SingleObj G)).obj (0 : Fin 1))
    AreEquivalentOver (nerveMap ((Functor.const (Fin 1)).obj (0 : Fin 2)))
        (nerveMap ((Functor.const (SingleObj G)).obj (0 : Fin 1))) (nerveMap (groupArrow a))
        (nerveMap (groupArrow b)) ∧
      (AreEquivalentOver (nerveMap (Discrete.functor (id : Fin 2 → Fin 2)))
        (nerveMap ((Functor.const (SingleObj G)).obj (0 : Fin 1))) (nerveMap (groupArrow a))
        (nerveMap (groupArrow b)) ↔ a = b) := by
  have := innerFibration_nerveMap ((Functor.const (SingleObj G)).obj (0 : Fin 1))
  refine ⟨(areEquivalentOver_nerveMap_relative_iff _ _).2 ⟨ComposableArrows.isoMk₁ (Iso.refl _)
    ⟨(b * a⁻¹ : G), (a * b⁻¹ : G), ?_, ?_⟩ ?_, fun _ => ⟨rfl, Subsingleton.elim _ _⟩,
      fun _ => ⟨rfl, rfl⟩⟩, fun h => ?_, fun h => h ▸ (equivalence_areEquivalentOver _ _).refl _⟩
  · exact show a * b⁻¹ * (b * a⁻¹) = 1 by group
  · exact show b * a⁻¹ * (a * b⁻¹) = 1 by group
  · exact show b * a⁻¹ * a = b * 1 by group
  · obtain ⟨e, -, he⟩ := (areEquivalentOver_nerveMap_relative_iff _ _).1 h
    obtain ⟨_, h₀ : e.hom.app 0 = 𝟙 _⟩ := he ⟨0⟩
    obtain ⟨_, h₁ : e.hom.app 1 = 𝟙 _⟩ := he ⟨1⟩
    have := e.hom.naturality (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)
    rwa [h₀, h₁, Category.comp_id, Category.id_comp] at this

end EndPoints

end Equivalent

end ComparisonTheorems.EquivalentOver.FunctorsOverSanity
