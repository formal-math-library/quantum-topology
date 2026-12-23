import Canon.Geometry.Manifold.Bordism.Halation.Germ
import Canon.Lemmas.FactorizationHomology.OpensEmbedding
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Germs along a submanifold and maps between systems of neighbourhoods

For an embedding `e` of `X` into the interior of `Y`, the copresheaf of the pro-manifold of
neighbourhoods of `X` in `Y` consists of germs along `X` of smooth maps. This file proves that
every map between two such pro-manifolds is induced by a smooth map between neighbourhoods,
unique up to shrinking, that composition of maps of pro-manifolds is composition of the smooth
maps, and that a smooth map inducing an isomorphism over `X` has, at the points of `X`, an
invertible derivative that takes the tangent spaces of `X` onto each other, so that it induces
isomorphisms of the normal spaces.
-/

open CategoryTheory Limits Opposite Manifold Module TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace SmoothManifoldCat.InteriorEmbedding

variable {X Y Y' Y'' : SmoothManifoldCat}

section Germ

variable (e : X.InteriorEmbedding Y)

/-- Restricting a smooth map to a smaller neighbourhood does not change its germ. -/
theorem germ_map_comp {U V : e.NbhdIndex} (h : U ⟶ V) {Z : SmoothManifoldCat}
    (f : Y.ofOpens V.1 ⟶ Z) : e.germ U (e.nbhdDiagram.map h ≫ f) = e.germ V f :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (colimit.w (e.nbhd.diagram.op ⋙ coyoneda) h.op) Z) f

/-- Every element of the copresheaf of the neighbourhoods of `X` in `Y` is the germ of a smooth
map defined on some neighbourhood. -/
theorem exists_germ_eq {Z : SmoothManifoldCat} (s : e.nbhd.copresheaf.obj Z) :
    ∃ (U : e.NbhdIndex) (f : Y.ofOpens U.1 ⟶ Z), e.germ U f = s := by
  obtain ⟨U, f, hf⟩ := Types.jointly_surjective'
    ((colimitObjIsoColimitCompEvaluation (e.nbhd.diagram.op ⋙ coyoneda) Z).hom s)
  refine ⟨U.unop, f, ?_⟩
  have h1 := ConcreteCategory.congr_hom (colimitObjIsoColimitCompEvaluation_ι_app_hom
    (e.nbhd.diagram.op ⋙ coyoneda) U Z) f
  exact (colimitObjIsoColimitCompEvaluation (e.nbhd.diagram.op ⋙ coyoneda) Z).toEquiv.injective
    (h1.trans hf)

/-- Two smooth maps have the same germ along `X` exactly when their restrictions to some smaller
neighbourhood are equal. -/
theorem germ_eq_germ_iff {U V : e.NbhdIndex} {Z : SmoothManifoldCat} (f : Y.ofOpens U.1 ⟶ Z)
    (g : Y.ofOpens V.1 ⟶ Z) :
    e.germ U f = e.germ V g ↔ ∃ (W : e.NbhdIndex) (hU : W ⟶ U) (hV : W ⟶ V),
      e.nbhdDiagram.map hU ≫ f = e.nbhdDiagram.map hV ≫ g := by
  let F := (e.nbhd.diagram.op ⋙ coyoneda) ⋙ (evaluation SmoothManifoldCat Type).obj Z
  let φ := colimitObjIsoColimitCompEvaluation (e.nbhd.diagram.op ⋙ coyoneda) Z
  have hφ : ∀ (W : e.NbhdIndex) (k : Y.ofOpens W.1 ⟶ Z),
      φ.hom (e.germ W k) = colimit.ι F (op W) k := fun W k =>
    ConcreteCategory.congr_hom (colimitObjIsoColimitCompEvaluation_ι_app_hom
      (e.nbhd.diagram.op ⋙ coyoneda) (op W) Z) k
  have key : e.germ U f = e.germ V g ↔ colimit.ι F (op U) f = colimit.ι F (op V) g :=
    ⟨fun h => by rw [← hφ, ← hφ, h],
      fun h => φ.toEquiv.injective ((hφ U f).trans (h.trans (hφ V g).symm))⟩
  refine key.trans ((Types.FilteredColimit.colimit_eq_iff F (i := op U) (j := op V)
    (xi := f) (xj := g)).trans ?_)
  constructor
  · rintro ⟨W, a, b, h⟩
    exact ⟨W.unop, a.unop, b.unop, h⟩
  · rintro ⟨W, a, b, h⟩
    exact ⟨op W, a.op, b.op, h⟩

/-- Two smooth maps with the same germ along `X` agree at the points of a smaller
neighbourhood. -/
theorem exists_eqOn_of_germ_eq {U V : e.NbhdIndex} {Z : SmoothManifoldCat} {f : Y.ofOpens U.1 ⟶ Z}
    {g : Y.ofOpens V.1 ⟶ Z} (h : e.germ U f = e.germ V g) :
    ∃ (W : e.NbhdIndex) (hU : W.1 ≤ U.1) (hV : W.1 ≤ V.1),
      ∀ (q : Y.M) (hq : q ∈ W.1), f.1 ⟨q, hU hq⟩ = g.1 ⟨q, hV hq⟩ := by
  obtain ⟨W, hU, hV, hW⟩ := (e.germ_eq_germ_iff f g).1 h
  exact ⟨W, leOfHom hU, leOfHom hV, fun q hq =>
    congrArg (fun m : Y.ofOpens W.1 ⟶ Z => m.1 ⟨q, hq⟩) hW⟩

/-- The copresheaf of the neighbourhoods acts on germs by composition. -/
theorem copresheaf_map_germ (U : e.NbhdIndex) {Z Z' : SmoothManifoldCat} (f : Y.ofOpens U.1 ⟶ Z)
    (h : Z ⟶ Z') : e.nbhd.copresheaf.map h (e.germ U f) = e.germ U (f ≫ h) :=
  (NatTrans.naturality_apply (colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op U)) h f).symm

end Germ

section Induced

variable (e : X.InteriorEmbedding Y) (e' : X.InteriorEmbedding Y') (e'' : X.InteriorEmbedding Y'')

/-- The halation of `e` carries the germ of a smooth map on a neighbourhood to its restriction
to `X`, an element of the copresheaf of the constant pro-manifold `X`. -/
theorem toNbhd_germ (U : e.NbhdIndex) {Z : SmoothManifoldCat} (f : Y.ofOpens U.1 ⟶ Z) :
    e.toNbhd.hom.unop.app Z (e.germ U f) =
      (colimit.ι ((ProManifold.of X).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩)).app Z
        (e.corestrict U ≫ f) := by
  have h : colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op U) ≫ e.toNbhd.hom.unop =
      coyoneda.map (e.corestrict U).op ≫
        colimit.ι ((ProManifold.of X).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩) := by
    unfold InteriorEmbedding.toNbhd
    exact colimit.ι_desc (F := e.nbhd.diagram.op ⋙ coyoneda) _ (op U)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h Z) f

/-- A smooth map out of `M` is determined by its class in the copresheaf of the constant
pro-manifold `M`. -/
theorem const_germ_injective (M Z : SmoothManifoldCat) : Function.Injective
    ((colimit.ι ((ProManifold.of M).diagram.op ⋙ coyoneda) (op ⟨⟨⟩⟩)).app Z) := by
  let G := (ProManifold.of M).diagram.op ⋙ coyoneda
  let F := G ⋙ (evaluation SmoothManifoldCat Type).obj Z
  let φ := colimitObjIsoColimitCompEvaluation G Z
  have hφ : ∀ k : M ⟶ Z, φ.hom ((colimit.ι G (op ⟨⟨⟩⟩)).app Z k) = colimit.ι F (op ⟨⟨⟩⟩) k :=
    fun k => ConcreteCategory.congr_hom
      (colimitObjIsoColimitCompEvaluation_ι_app_hom G (op ⟨⟨⟩⟩) Z) k
  intro f g h
  have h' : colimit.ι F (op ⟨⟨⟩⟩) f = colimit.ι F (op ⟨⟨⟩⟩) g :=
    (hφ f).symm.trans ((congrArg φ.hom h).trans (hφ g))
  obtain ⟨k, a, b, hab⟩ := (Types.FilteredColimit.colimit_eq_iff F).1 h'
  have hf : F.map a f = f := Category.id_comp f
  have hg : F.map b g = g := Category.id_comp g
  exact hf.symm.trans (hab.trans hg)

/-- The inclusion of a neighbourhood has the germ of the inclusion of the interior. -/
theorem germ_inclusion (V : e.NbhdIndex) :
    e.germ V (Y.inclusion V.1) = e.germ e.interiorNbhd (Y.inclusion e.interiorNbhd.1) :=
  (e.germ_map_comp (homOfLE (show V ≤ e.interiorNbhd from V.2.2))
    (Y.inclusion e.interiorNbhd.1)).symm.symm ▸ rfl

variable {e e' e''}

/-- Every map between the pro-manifolds of neighbourhoods is induced by a smooth map defined on
some neighbourhood. -/
theorem exists_isInducedBy (ψ : e.nbhd ⟶ e'.nbhd) :
    ∃ (U : e.NbhdIndex) (g : Y.ofOpens U.1 ⟶ Y'), e.IsInducedBy e' ψ U g := by
  obtain ⟨U, g, h⟩ := e.exists_germ_eq
    (ψ.hom.unop.app Y' (e'.germ e'.interiorNbhd (Y'.inclusion e'.interiorNbhd.1)))
  exact ⟨U, g, h.symm⟩

/-- The identity is induced by the inclusion of the interior. -/
theorem isInducedBy_id : e.IsInducedBy e (𝟙 e.nbhd) e.interiorNbhd (Y.inclusion e.interiorNbhd.1) :=
  rfl

/-- Two smooth maps inducing the same map of pro-manifolds agree on a smaller neighbourhood. -/
theorem IsInducedBy.exists_eqOn {ψ : e.nbhd ⟶ e'.nbhd} {U V : e.NbhdIndex}
    {g : Y.ofOpens U.1 ⟶ Y'} {g' : Y.ofOpens V.1 ⟶ Y'} (h : e.IsInducedBy e' ψ U g)
    (h' : e.IsInducedBy e' ψ V g') :
    ∃ (W : e.NbhdIndex) (hU : W.1 ≤ U.1) (hV : W.1 ≤ V.1),
      ∀ (q : Y.M) (hq : q ∈ W.1), g.1 ⟨q, hU hq⟩ = g'.1 ⟨q, hV hq⟩ :=
  e.exists_eqOn_of_germ_eq (h.symm.trans h')

/-- A map of pro-manifolds induced by `g` sends the germ of a smooth map `f` on a neighbourhood
`V'` of `X` in `Y'` to the germ of `f` after `g`: on a small neighbourhood `g` takes values in
`V'`, as a smooth map `k`, and the germ is that of `k` followed by `f`. -/
theorem IsInducedBy.exists_app_germ {ψ : e.nbhd ⟶ e'.nbhd} {U : e.NbhdIndex}
    {g : Y.ofOpens U.1 ⟶ Y'} (h : e.IsInducedBy e' ψ U g) (V' : e'.NbhdIndex) :
    ∃ (W : e.NbhdIndex) (hWU : W.1 ≤ U.1) (k : Y.ofOpens W.1 ⟶ Y'.ofOpens V'.1),
      (∀ q : W.1, ((k.1 q : V'.1) : Y'.M) = g.1 ⟨q.1, hWU q.2⟩) ∧
      ∀ {Z : SmoothManifoldCat} (f : Y'.ofOpens V'.1 ⟶ Z),
        ψ.hom.unop.app Z (e'.germ V' f) = e.germ W (k ≫ f) := by
  obtain ⟨W₀, k₀, hk₀⟩ := e.exists_germ_eq
    (ψ.hom.unop.app (Y'.ofOpens V'.1) (e'.germ V' (𝟙 (Y'.ofOpens V'.1))))
  have hnat : ∀ {Z : SmoothManifoldCat} (f : Y'.ofOpens V'.1 ⟶ Z),
      ψ.hom.unop.app Z (e'.germ V' f) = e.germ W₀ (k₀ ≫ f) := by
    intro Z f
    have h1 : e'.germ V' f = e'.nbhd.copresheaf.map f (e'.germ V' (𝟙 (Y'.ofOpens V'.1))) := by
      rw [copresheaf_map_germ, Category.id_comp]
    rw [h1, NatTrans.naturality_apply ψ.hom.unop f, ← hk₀, copresheaf_map_germ]
  have hincl : e.germ W₀ (k₀ ≫ Y'.inclusion V'.1) = e.germ U g := by
    rw [← hnat, e'.germ_inclusion V']
    exact h
  obtain ⟨W, hW₀, hU, hW⟩ := e.exists_eqOn_of_germ_eq hincl
  refine ⟨W, hU, e.nbhdDiagram.map (homOfLE hW₀) ≫ k₀, fun q => hW q.1 q.2, fun f => ?_⟩
  rw [hnat]
  exact (e.germ_map_comp (homOfLE hW₀) (k₀ ≫ f)).symm

/-- Composition of maps of pro-manifolds is composition of the smooth maps that induce them. -/
theorem IsInducedBy.comp {ψ : e.nbhd ⟶ e'.nbhd} {ψ' : e'.nbhd ⟶ e''.nbhd} {U : e.NbhdIndex}
    {g : Y.ofOpens U.1 ⟶ Y'} {U' : e'.NbhdIndex} {g' : Y'.ofOpens U'.1 ⟶ Y''}
    (h : e.IsInducedBy e' ψ U g) (h' : e'.IsInducedBy e'' ψ' U' g') :
    ∃ (W : e.NbhdIndex) (hWU : W.1 ≤ U.1) (k : Y.ofOpens W.1 ⟶ Y'.ofOpens U'.1),
      (∀ q : W.1, ((k.1 q : U'.1) : Y'.M) = g.1 ⟨q.1, hWU q.2⟩) ∧
      e.IsInducedBy e'' (ψ ≫ ψ') W (k ≫ g') := by
  obtain ⟨W, hWU, k, hk, happ⟩ := h.exists_app_germ U'
  refine ⟨W, hWU, k, hk, ?_⟩
  have h2 := happ g'
  rw [← h'] at h2
  exact h2

/-- A smooth map inducing a map of halations over `X` restricts on `X` to the second
embedding. -/
theorem IsInducedBy.apply_emb {ψ : e.nbhd ⟶ e'.nbhd} {U : e.NbhdIndex}
    {g : Y.ofOpens U.1 ⟶ Y'} (h : e.IsInducedBy e' ψ U g) (hψ : e.toNbhd ≫ ψ = e'.toNbhd)
    (x : X.M) : g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = e'.toFun x := by
  have h1 : e.toNbhd.hom.unop.app Y' (ψ.hom.unop.app Y'
      (e'.germ e'.interiorNbhd (Y'.inclusion e'.interiorNbhd.1))) =
      e'.toNbhd.hom.unop.app Y' (e'.germ e'.interiorNbhd (Y'.inclusion e'.interiorNbhd.1)) :=
    congrArg (fun m : ProManifold.of X ⟶ e'.nbhd => m.hom.unop.app Y'
      (e'.germ e'.interiorNbhd (Y'.inclusion e'.interiorNbhd.1))) hψ
  rw [h, toNbhd_germ, toNbhd_germ] at h1
  exact congrArg (fun m : X ⟶ Y' => m.1 x) (const_germ_injective X Y' h1)

end Induced

section Derivative

/-- A smooth map is differentiable at every point. -/
theorem mdifferentiableAt_hom {Z Z' : SmoothManifoldCat} (f : Z ⟶ Z') (z : Z.M) :
    MDifferentiableAt Z.I Z'.I f.1 z :=
  (f.2 z).mdifferentiableAt (by simp)

/-- The derivative of the restriction of a smooth map to a smaller open subset is its
derivative. -/
theorem mfderiv_comp_opens_inclusion {U W : Opens Y.M} (h : W ≤ U) {Z : SmoothManifoldCat}
    (f : Y.ofOpens U ⟶ Z) (q : W) :
    (mfderiv Y.I Z.I (f.1 ∘ (Opens.inclusion h : W → U)) q : Y.E →L[ℝ] Z.E) =
      mfderiv Y.I Z.I f.1 (Opens.inclusion h q) := by
  have hc := mfderiv_comp (I := Y.I) (I' := Y.I) (I'' := Z.I) q
    (mdifferentiableAt_hom f (Opens.inclusion h q))
    ((contMDiff_inclusion (I := Y.I) (n := 1) h q).mdifferentiableAt one_ne_zero)
  rw [FactorizationHomology.mfderiv_opens_inclusion] at hc
  exact hc

/-- Two smooth maps that agree on an open set have the same derivative at its points. -/
theorem mfderiv_eq_of_eqOn {U V W : Opens Y.M} (hU : W ≤ U) (hV : W ≤ V) {Z : SmoothManifoldCat}
    (f : Y.ofOpens U ⟶ Z) (g : Y.ofOpens V ⟶ Z)
    (h : ∀ (q : Y.M) (hq : q ∈ W), f.1 ⟨q, hU hq⟩ = g.1 ⟨q, hV hq⟩) (p : Y.M) (hp : p ∈ W) :
    (mfderiv Y.I Z.I f.1 ⟨p, hU hp⟩ : Y.E →L[ℝ] Z.E) = mfderiv Y.I Z.I g.1 ⟨p, hV hp⟩ := by
  have h1 := mfderiv_comp_opens_inclusion hU f ⟨p, hp⟩
  have h2 := mfderiv_comp_opens_inclusion hV g ⟨p, hp⟩
  have h3 : f.1 ∘ (Opens.inclusion hU : W → U) = g.1 ∘ (Opens.inclusion hV : W → V) :=
    funext fun q => h q.1 q.2
  rw [h3] at h1
  exact h1.symm.trans h2

/-- The derivative of a smooth map with values in an open subset of `Y'` is that of the map
followed by the inclusion into `Y'`. -/
theorem mfderiv_subtype_val_comp {Z : SmoothManifoldCat} {V' : Opens Y'.M}
    (k : Z ⟶ Y'.ofOpens V') (q : Z.M) :
    (mfderiv Z.I Y'.I ((Subtype.val : V' → Y'.M) ∘ k.1) q : Z.E →L[ℝ] Y'.E) =
      mfderiv Z.I Y'.I k.1 q := by
  have hc := mfderiv_comp (I := Z.I) (I' := Y'.I) (I'' := Y'.I) q
    ((contMDiff_subtype_val (I := Y'.I) (U := V') (n := 1) (k.1 q)).mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_hom k q)
  rw [Manifold.mfderiv_opens_subtype_val] at hc
  exact hc

/-- The derivative of a smooth map with values in an open subset of `Y'` is that of the map into
`Y'`. -/
theorem mfderiv_eq_of_val_eq {U : Opens Y.M} {V' : Opens Y'.M} (k : Y.ofOpens U ⟶ Y'.ofOpens V')
    (g : Y.ofOpens U ⟶ Y') (h : ∀ q : U, ((k.1 q : V') : Y'.M) = g.1 q) (q : U) :
    (mfderiv Y.I Y'.I k.1 q : Y.E →L[ℝ] Y'.E) = mfderiv Y.I Y'.I g.1 q := by
  have h3 : (Subtype.val : V' → Y'.M) ∘ k.1 = g.1 := funext h
  rw [← h3]
  exact (mfderiv_subtype_val_comp k q).symm

/-- The derivative of a smooth map depends only on the point. -/
theorem mfderiv_congr_point {Z Z' : SmoothManifoldCat} (f : Z ⟶ Z') {p q : Z.M} (h : p = q) :
    (mfderiv Z.I Z'.I f.1 p : Z.E →L[ℝ] Z'.E) = mfderiv Z.I Z'.I f.1 q := by
  subst h
  rfl

variable {e : X.InteriorEmbedding Y} {e' : X.InteriorEmbedding Y'}
  {e'' : X.InteriorEmbedding Y''}

/-- Chain rule along `X`: if the smooth map `g` restricts on `X` to the second embedding, its
derivative takes the derivative of the first embedding to that of the second. -/
theorem mfderiv_comp_mfderiv_emb {U : e.NbhdIndex} (g : Y.ofOpens U.1 ⟶ Y')
    (hg : ∀ x, g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = e'.toFun x) (x : X.M) :
    (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E).comp
      (mfderiv X.I Y.I e.toFun x : X.E →L[ℝ] Y.E) = mfderiv X.I Y'.I e'.toFun x := by
  have h1 := mfderiv_comp (I := X.I) (I' := Y.I) (I'' := Y'.I) x
    (mdifferentiableAt_hom g ((e.corestrict U).1 x)) (mdifferentiableAt_hom (e.corestrict U) x)
  have h2 : g.1 ∘ (e.corestrict U).1 = e'.toFun := funext hg
  have h3 := mfderiv_subtype_val_comp (e.corestrict U) x
  rw [h2, ← h3] at h1
  exact h1.symm

/-- Composition of maps of pro-manifolds is composition of the smooth maps that induce them, and
at the points of `X` the derivative of the composite is the composite of the derivatives. -/
theorem IsInducedBy.exists_comp {ψ : e.nbhd ⟶ e'.nbhd} {ψ' : e'.nbhd ⟶ e''.nbhd}
    {U : e.NbhdIndex} {g : Y.ofOpens U.1 ⟶ Y'} {U' : e'.NbhdIndex} {g' : Y'.ofOpens U'.1 ⟶ Y''}
    (h : e.IsInducedBy e' ψ U g) (h' : e'.IsInducedBy e'' ψ' U' g')
    (hg : ∀ x, g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = e'.toFun x) :
    ∃ (W : e.NbhdIndex) (m : Y.ofOpens W.1 ⟶ Y''), e.IsInducedBy e'' (ψ ≫ ψ') W m ∧
      ∀ x, (mfderiv Y.I Y''.I m.1 ⟨e.toFun x, W.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y''.E) =
        (mfderiv Y'.I Y''.I g'.1 ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ : Y'.E →L[ℝ] Y''.E).comp
          (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E) := by
  obtain ⟨W, hWU, k, hk, hcomp⟩ := h.comp h'
  refine ⟨W, k ≫ g', hcomp, fun x => ?_⟩
  have hxW : e.toFun x ∈ W.1 := W.2.1 ⟨x, rfl⟩
  have h3 := mfderiv_comp (I := Y.I) (I' := Y'.I) (I'' := Y''.I) (⟨e.toFun x, hxW⟩ : W.1)
    (mdifferentiableAt_hom g' (k.1 ⟨e.toFun x, hxW⟩)) (mdifferentiableAt_hom k ⟨e.toFun x, hxW⟩)
  have h4 : k.1 ⟨e.toFun x, hxW⟩ = ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ :=
    Subtype.ext ((hk ⟨e.toFun x, hxW⟩).trans (hg x))
  have h5 := mfderiv_eq_of_val_eq k (e.nbhdDiagram.map (homOfLE hWU) ≫ g) hk ⟨e.toFun x, hxW⟩
  have h6 := mfderiv_comp_opens_inclusion hWU g ⟨e.toFun x, hxW⟩
  have h7 := mfderiv_congr_point g' h4
  have h8 : (mfderiv Y.I Y'.I k.1 ⟨e.toFun x, hxW⟩ : Y.E →L[ℝ] Y'.E) =
      mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ := h5.trans h6
  rw [h7, h8] at h3
  exact h3

/-- A smooth map inducing the identity of the pro-manifold of neighbourhoods has the identity as
its derivative at the points of `X`. -/
theorem IsInducedBy.mfderiv_eq_id {U : e.NbhdIndex} {g : Y.ofOpens U.1 ⟶ Y}
    (h : e.IsInducedBy e (𝟙 e.nbhd) U g) (x : X.M) :
    (mfderiv Y.I Y.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y.E) =
      ContinuousLinearMap.id ℝ Y.E := by
  obtain ⟨W, hWU, hWI, heq⟩ := h.exists_eqOn isInducedBy_id
  have h1 := mfderiv_eq_of_eqOn hWU hWI g (Y.inclusion e.interiorNbhd.1) heq
    (e.toFun x) (W.2.1 ⟨x, rfl⟩)
  have h2 : (mfderiv Y.I Y.I (Y.inclusion e.interiorNbhd.1).1
      ⟨e.toFun x, hWI (W.2.1 ⟨x, rfl⟩)⟩ : Y.E →L[ℝ] Y.E) = ContinuousLinearMap.id ℝ Y.E :=
    Manifold.mfderiv_opens_subtype_val _ _
  exact h1.trans h2

/-- If the maps of pro-manifolds induced by `g` and by `g'` compose to the identity, then at a
point of `X` the derivative of `g'` is a left inverse of the derivative of `g`. -/
theorem IsInducedBy.mfderiv_comp_eq_id {ψ : e.nbhd ⟶ e'.nbhd} {ψ' : e'.nbhd ⟶ e.nbhd}
    {U : e.NbhdIndex} {g : Y.ofOpens U.1 ⟶ Y'} {U' : e'.NbhdIndex} {g' : Y'.ofOpens U'.1 ⟶ Y}
    (h : e.IsInducedBy e' ψ U g) (h' : e'.IsInducedBy e ψ' U' g') (hψ : ψ ≫ ψ' = 𝟙 e.nbhd)
    (hg : ∀ x, g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = e'.toFun x) (x : X.M) :
    (mfderiv Y'.I Y.I g'.1 ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ : Y'.E →L[ℝ] Y.E).comp
      (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E) =
      ContinuousLinearMap.id ℝ Y.E := by
  obtain ⟨W, m, hm, hder⟩ := h.exists_comp h' hg
  rw [hψ] at hm
  exact (hder x).symm.trans (hm.mfderiv_eq_id x)

end Derivative

section Coorientation

variable {e : X.InteriorEmbedding Y} {e' : X.InteriorEmbedding Y'}
  {e'' : X.InteriorEmbedding Y''}

/-- Two embeddings of `X` whose ambient model spaces are linearly isomorphic have ambient
manifolds of the same dimension. -/
theorem dim_eq_of_comp_eq_id (e : X.InteriorEmbedding Y) (e' : X.InteriorEmbedding Y')
    (D : Y.E →L[ℝ] Y'.E) (D' : Y'.E →L[ℝ] Y.E) (h₁ : D'.comp D = ContinuousLinearMap.id ℝ Y.E)
    (h₂ : D.comp D' = ContinuousLinearMap.id ℝ Y'.E) : e.dim = e'.dim :=
  (LinearEquiv.ofLinearMap (D : Y.E →ₗ[ℝ] Y'.E) (D' : Y'.E →ₗ[ℝ] Y.E)
    (LinearMap.ext fun v => DFunLike.congr_fun h₂ v)
    (LinearMap.ext fun v => DFunLike.congr_fun h₁ v)).finrank_eq

/-- Two embeddings of `X` whose ambient model spaces are linearly isomorphic have the same
codimension. -/
theorem codim_eq_of_comp_eq_id (e : X.InteriorEmbedding Y) (e' : X.InteriorEmbedding Y')
    (D : Y.E →L[ℝ] Y'.E) (D' : Y'.E →L[ℝ] Y.E) (h₁ : D'.comp D = ContinuousLinearMap.id ℝ Y.E)
    (h₂ : D.comp D' = ContinuousLinearMap.id ℝ Y'.E) : e.codim = e'.codim := by
  unfold codim
  rw [dim_eq_of_comp_eq_id e e' D D' h₁ h₂]

/-- A linear isomorphism of the ambient tangent spaces that takes the derivative of the first
embedding to that of the second carries every frame of the first normal space to a frame of the
second, vector by vector. -/
theorem exists_basis_normalSpace (x : X.M) (D : Y.E →L[ℝ] Y'.E) (D' : Y'.E →L[ℝ] Y.E)
    (h₁ : D'.comp D = ContinuousLinearMap.id ℝ Y.E)
    (h₂ : D.comp D' = ContinuousLinearMap.id ℝ Y'.E)
    (hD : D.comp (mfderiv X.I Y.I e.toFun x : X.E →L[ℝ] Y.E) = mfderiv X.I Y'.I e'.toFun x)
    (b : Basis (Fin e.codim) ℝ (e.normalSpace x)) :
    ∃ b' : Basis (Fin e'.codim) ℝ (e'.normalSpace x),
      ∀ (i : Fin e.codim) (j : Fin e'.codim), i.val = j.val →
        ∀ v : TangentSpace Y.I (e.toFun x), b i = Submodule.Quotient.mk v →
          b' j = Submodule.Quotient.mk (D v) := by
  have hcodim := codim_eq_of_comp_eq_id e e' D D' h₁ h₂
  let L : TangentSpace Y.I (e.toFun x) ≃ₗ[ℝ] TangentSpace Y'.I (e'.toFun x) :=
    LinearEquiv.ofLinearMap (D : Y.E →ₗ[ℝ] Y'.E) (D' : Y'.E →ₗ[ℝ] Y.E)
      (LinearMap.ext fun v => DFunLike.congr_fun h₂ v)
      (LinearMap.ext fun v => DFunLike.congr_fun h₁ v)
  have hmap : (LinearMap.range (mfderiv X.I Y.I e.toFun x :
      TangentSpace X.I x →ₗ[ℝ] TangentSpace Y.I (e.toFun x))).map
      (L : TangentSpace Y.I (e.toFun x) →ₗ[ℝ] TangentSpace Y'.I (e'.toFun x)) =
      LinearMap.range (mfderiv X.I Y'.I e'.toFun x :
        TangentSpace X.I x →ₗ[ℝ] TangentSpace Y'.I (e'.toFun x)) := by
    rw [← LinearMap.range_comp]
    exact congrArg (fun A : X.E →L[ℝ] Y'.E => LinearMap.range (A : X.E →ₗ[ℝ] Y'.E)) hD
  refine ⟨((b.map (Submodule.Quotient.equiv _ _ L hmap)).reindex (finCongr hcodim)), ?_⟩
  intro i j hij v hv
  have hi : (finCongr hcodim).symm j = i := Fin.ext hij.symm
  rw [Basis.reindex_apply, hi, Basis.map_apply, hv, Submodule.Quotient.equiv_apply,
    Submodule.mapQ_apply]
  rfl

/-- Whether a smooth map carries one coorientation to another depends only on its derivative at
the points of `X`. -/
theorem CarriesCoorientation.congr {U V : e.NbhdIndex} {g : Y.ofOpens U.1 ⟶ Y'}
    {g₂ : Y.ofOpens V.1 ⟶ Y'} {c : e.Coorientation} {c' : e'.Coorientation}
    (hc : e.CarriesCoorientation e' U g c c')
    (h : ∀ x, (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E) =
      mfderiv Y.I Y'.I g₂.1 ⟨e.toFun x, V.2.1 ⟨x, rfl⟩⟩) :
    e.CarriesCoorientation e' V g₂ c c' := by
  intro x b b' hb
  refine hc x b b' fun i j hij => ?_
  obtain ⟨v, hv, hv'⟩ := hb i j hij
  exact ⟨v, hv, hv'.trans (congrArg Submodule.Quotient.mk (DFunLike.congr_fun (h x).symm v))⟩

/-- A smooth map whose derivative at the points of `X` is the identity carries a coorientation
to itself and to no other. -/
theorem carriesCoorientation_iff_eq {U : e.NbhdIndex} {g : Y.ofOpens U.1 ⟶ Y}
    (h : ∀ x, (mfderiv Y.I Y.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y.E) =
      ContinuousLinearMap.id ℝ Y.E) (c c' : e.Coorientation) :
    e.CarriesCoorientation e U g c c' ↔ c = c' := by
  constructor
  · intro hc
    ext x
    obtain ⟨V, hV, v, -, -, hb⟩ := c.exists_frame x
    obtain ⟨b, -, hbo⟩ := hb x (mem_of_mem_nhds hV)
    have h1 := hc x b b fun i j hij => by
      obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (b i)
      have hi : i = j := Fin.ext hij
      subst hi
      exact ⟨w, hw.symm, hw.symm.trans
        (congrArg Submodule.Quotient.mk (DFunLike.congr_fun (h x).symm w))⟩
    exact hbo.symm.trans (h1.1 hbo)
  · rintro rfl x b b' hb
    have hbb : b' = b := Basis.eq_of_apply_eq fun i => by
      obtain ⟨w, hw, hw'⟩ := hb i i rfl
      exact hw'.trans ((congrArg Submodule.Quotient.mk (DFunLike.congr_fun (h x) w)).trans
        hw.symm)
    rw [hbb]

/-- If `g` carries `c` to `c'` and the derivative of `g'` is inverse to that of `g` at the points
of `X`, then `g'` carries `c'` to `c`. -/
theorem CarriesCoorientation.symm {U : e.NbhdIndex} {g : Y.ofOpens U.1 ⟶ Y'}
    {U' : e'.NbhdIndex} {g' : Y'.ofOpens U'.1 ⟶ Y} {c : e.Coorientation} {c' : e'.Coorientation}
    (hc : e.CarriesCoorientation e' U g c c')
    (hinv : ∀ x, (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E).comp
      (mfderiv Y'.I Y.I g'.1 ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ : Y'.E →L[ℝ] Y.E) =
      ContinuousLinearMap.id ℝ Y'.E) :
    e'.CarriesCoorientation e U' g' c' c := by
  intro x b' b hb
  refine (hc x b b' fun i j hij => ?_).symm
  obtain ⟨w, hw, hw'⟩ := hb j i hij.symm
  exact ⟨mfderiv Y'.I Y.I g'.1 ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ w, hw', hw.trans
    (congrArg Submodule.Quotient.mk (DFunLike.congr_fun (hinv x) w).symm)⟩

/-- If `g` carries `c` to `c'` and `g'` carries `c'` to `c''`, then a smooth map whose derivative
at the points of `X` is the composite of theirs carries `c` to `c''`, provided the derivative of
`g` is invertible there and takes the tangent spaces of `X` to each other. -/
theorem CarriesCoorientation.trans {U : e.NbhdIndex} {g : Y.ofOpens U.1 ⟶ Y'}
    {U' : e'.NbhdIndex} {g' : Y'.ofOpens U'.1 ⟶ Y''} {W : e.NbhdIndex} {m : Y.ofOpens W.1 ⟶ Y''}
    {U₀ : e'.NbhdIndex} {g₀ : Y'.ofOpens U₀.1 ⟶ Y}
    {c : e.Coorientation} {c' : e'.Coorientation} {c'' : e''.Coorientation}
    (hc : e.CarriesCoorientation e' U g c c') (hc' : e'.CarriesCoorientation e'' U' g' c' c'')
    (hm : ∀ x, (mfderiv Y.I Y''.I m.1 ⟨e.toFun x, W.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y''.E) =
      (mfderiv Y'.I Y''.I g'.1 ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ : Y'.E →L[ℝ] Y''.E).comp
        (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E))
    (hg : ∀ x, (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E).comp
      (mfderiv X.I Y.I e.toFun x : X.E →L[ℝ] Y.E) = mfderiv X.I Y'.I e'.toFun x)
    (h₁ : ∀ x, (mfderiv Y'.I Y.I g₀.1 ⟨e'.toFun x, U₀.2.1 ⟨x, rfl⟩⟩ : Y'.E →L[ℝ] Y.E).comp
      (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E) =
      ContinuousLinearMap.id ℝ Y.E)
    (h₂ : ∀ x, (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E).comp
      (mfderiv Y'.I Y.I g₀.1 ⟨e'.toFun x, U₀.2.1 ⟨x, rfl⟩⟩ : Y'.E →L[ℝ] Y.E) =
      ContinuousLinearMap.id ℝ Y'.E) :
    e.CarriesCoorientation e'' W m c c'' := by
  intro x b b'' hb
  have hcodim := codim_eq_of_comp_eq_id e e' _ _ (h₁ x) (h₂ x)
  obtain ⟨b', hb'⟩ := exists_basis_normalSpace x _ _ (h₁ x) (h₂ x) (hg x) b
  refine (hc x b b' fun i j hij => ?_).trans (hc' x b' b'' fun j l hjl => ?_)
  · obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (b i)
    exact ⟨v, hv.symm, hb' i j hij v hv.symm⟩
  · obtain ⟨v, hv, hv''⟩ := hb (Fin.cast hcodim.symm j) l hjl
    exact ⟨mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ v,
      hb' (Fin.cast hcodim.symm j) j rfl v hv,
      hv''.trans (congrArg Submodule.Quotient.mk (DFunLike.congr_fun (hm x) v))⟩

/-- A smooth map that induces an isomorphism over `X` of the halations of two embeddings
restricts on `X` to the second embedding, and a smooth map inducing the inverse isomorphism has,
at the points of `X`, the inverse derivative. -/
theorem exists_inverse_of_iso (χ : Under.mk e.toNbhd ≅ Under.mk e'.toNbhd) {U : e.NbhdIndex}
    {g : Y.ofOpens U.1 ⟶ Y'} (h : e.IsInducedBy e' χ.hom.right U g) :
    (∀ x, g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = e'.toFun x) ∧
      ∃ (U' : e'.NbhdIndex) (g' : Y'.ofOpens U'.1 ⟶ Y), e'.IsInducedBy e χ.inv.right U' g' ∧
        (∀ x, (mfderiv Y'.I Y.I g'.1 ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ : Y'.E →L[ℝ] Y.E).comp
          (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E) =
          ContinuousLinearMap.id ℝ Y.E) ∧
        ∀ x, (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y.E →L[ℝ] Y'.E).comp
          (mfderiv Y'.I Y.I g'.1 ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ : Y'.E →L[ℝ] Y.E) =
          ContinuousLinearMap.id ℝ Y'.E := by
  have hg : ∀ x, g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ = e'.toFun x :=
    fun x => h.apply_emb (Under.w χ.hom) x
  obtain ⟨U', g', h'⟩ := exists_isInducedBy (e := e') (e' := e) χ.inv.right
  have hg' : ∀ x, g'.1 ⟨e'.toFun x, U'.2.1 ⟨x, rfl⟩⟩ = e.toFun x :=
    fun x => h'.apply_emb (Under.w χ.inv) x
  exact ⟨hg, U', g', h',
    h.mfderiv_comp_eq_id h' (congrArg CommaMorphism.right χ.hom_inv_id) hg,
    h'.mfderiv_comp_eq_id h (congrArg CommaMorphism.right χ.inv_hom_id) hg'⟩

end Coorientation

end SmoothManifoldCat.InteriorEmbedding

end
