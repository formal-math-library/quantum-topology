import Canon.Geometry.Manifold.Bordism.Halation.TwoHalo
import Canon.Geometry.Manifold.Bordism.Halation.Germ.Sanity
import Canon.Geometry.Manifold.Bordism.Halation.Sanity
import Canon.Lemmas.Bordism.HalationCoorientation
import Canon.Lemmas.Bordism.HalationGerm
import Canon.Lemmas.Bordism.HalationOriginPlane

/-!
# Tests for 2-halos as chains of pro-manifolds

The coorientations of a halation: the relation between cooriented presentations is an equivalence
relation, a presentation carries each coorientation of the halation at most once, a halation of
codimension `0` has exactly one coorientation, an inclusion that is no halation has none, and the
`x`-axis of the plane has two that differ.

Inclusions of halations: a map induced by an embedding of a neighbourhood is one; an inclusion is
an immersion along `X` in every pair of presentations; the collapsed chain
`pt ⊆ (ℝ, 0) → (ℝ², 0)`, whose second map is the germ of a constant map, has the two halations
and their coorientations and is not an inclusion.

2-halos: the haloed point `pt ⊆ (ℝ, 0) ⊆ (ℝ², 0)`, on which the two normals of the origin of the
line and the two frames of the origin of the plane give four different 2-halos; the haloed line
`ℝ ⊆ ℝ ⊆ ℝ²` with the normal `(0, 1)`, the same chain with the normal `(0, -1)`, which is another
2-halo, and the haloed plane; the dimensions of the halations of a 2-halo, which are not
isomorphic over a nonempty manifold of dimension below `2`; no 2-halo in dimension above `2`, as
for Euclidean space of dimension `3`; compact examples in both clauses, the point and the sphere
`S²`; every 2-halo presented by embeddings gives one and every 2-halo over a nonempty manifold is
so presented, with the two halations, the inclusion between them and the coorientations.

Haloed manifolds: the haloed line, the haloed plane and the haloed point; the manifold does not
determine the haloed manifold.
-/

noncomputable section

namespace TwoHaloChecks

open CategoryTheory Limits Opposite Manifold Module TopologicalSpace Topology SmoothManifoldCat
  ProManifold HalationChecks
open scoped ContDiff

variable {X : SmoothManifoldCat} {P : ProManifold}

/-! ### Coorientations of a halation -/

section Coorientation

/-- The coorientation of `f` presented by the embedding `e`, the identification `φ` and the
coorientation `c` of `e`. -/
def coorientationOf (f : ProManifold.of X ⟶ P) {Y : SmoothManifoldCat}
    (e : X.InteriorEmbedding Y) (φ : Under.mk f ≅ Under.mk e.toNbhd) (c : e.Coorientation) :
    TwoHalo.Coorientation f :=
  Quot.mk _ ⟨Y, e, φ, c⟩

/-- Every coorientation of `f` is presented by a cooriented embedding. -/
theorem exists_coorientationOf (f : ProManifold.of X ⟶ P) (γ : TwoHalo.Coorientation f) :
    ∃ (Y : SmoothManifoldCat) (e : X.InteriorEmbedding Y) (φ : Under.mk f ≅ Under.mk e.toNbhd)
      (c : e.Coorientation), γ = coorientationOf f e φ c := by
  obtain ⟨⟨Y, e, φ, c⟩, rfl⟩ := Quot.exists_rep γ
  exact ⟨Y, e, φ, c, rfl⟩

/-- A cooriented presentation presents the same coorientation as itself. -/
theorem sameCoorientation_refl (f : ProManifold.of X ⟶ P)
    (p : TwoHalo.CoorientedPresentation f) : TwoHalo.SameCoorientation f p p := by
  obtain ⟨Y, e, φ, c⟩ := p
  have hid : φ.inv.right ≫ φ.hom.right = 𝟙 e.nbhd := congrArg CommaMorphism.right φ.inv_hom_id
  refine ⟨e.interiorNbhd, Y.inclusion e.interiorNbhd.1, ?_, ?_⟩
  · change e.IsInducedBy e (φ.inv.right ≫ φ.hom.right) _ _
    rw [hid]
    exact InteriorEmbedding.isInducedBy_id
  · exact (InteriorEmbedding.carriesCoorientation_iff_eq
      (fun x => InteriorEmbedding.isInducedBy_id.mfderiv_eq_id x) c c).2 rfl

/-- Presenting the same coorientation is a symmetric relation. -/
theorem sameCoorientation_symm (f : ProManifold.of X ⟶ P)
    {p q : TwoHalo.CoorientedPresentation f} (h : TwoHalo.SameCoorientation f p q) :
    TwoHalo.SameCoorientation f q p := by
  obtain ⟨Y, e, φ, c⟩ := p
  obtain ⟨Y', e', φ', c'⟩ := q
  obtain ⟨U, g, hI, hC⟩ := h
  obtain ⟨-, U', g', hI', -, h₂⟩ :=
    InteriorEmbedding.exists_inverse_of_iso (φ.symm ≪≫ φ') hI
  exact ⟨U', g', hI', hC.symm h₂⟩

/-- Presenting the same coorientation is a transitive relation. -/
theorem sameCoorientation_trans (f : ProManifold.of X ⟶ P)
    {p q r : TwoHalo.CoorientedPresentation f} (h : TwoHalo.SameCoorientation f p q)
    (h' : TwoHalo.SameCoorientation f q r) : TwoHalo.SameCoorientation f p r := by
  obtain ⟨Y, e, φ, c⟩ := p
  obtain ⟨Y', e', φ', c'⟩ := q
  obtain ⟨Y'', e'', φ'', c''⟩ := r
  obtain ⟨U, g, hI, hC⟩ := h
  obtain ⟨U', g', hI', hC'⟩ := h'
  obtain ⟨hg, U₀, g₀, -, h₁, h₂⟩ :=
    InteriorEmbedding.exists_inverse_of_iso (φ.symm ≪≫ φ') hI
  obtain ⟨W, m, hm, hder⟩ := hI.exists_comp hI' hg
  have hid : φ'.hom.right ≫ φ'.inv.right = 𝟙 P := congrArg CommaMorphism.right φ'.hom_inv_id
  have hcancel : φ'.hom.right ≫ φ'.inv.right ≫ φ''.hom.right = φ''.hom.right := by
    rw [← Category.assoc, hid]
    exact Category.id_comp _
  have hcomp : (φ.inv.right ≫ φ'.hom.right) ≫ φ'.inv.right ≫ φ''.hom.right =
      φ.inv.right ≫ φ''.hom.right := by
    rw [Category.assoc, hcancel]
  rw [hcomp] at hm
  exact ⟨W, m, hm, hC.trans hC' hder
    (fun x => InteriorEmbedding.mfderiv_comp_mfderiv_emb g hg x) h₁ h₂⟩

/-- Presenting the same coorientation is an equivalence relation. -/
theorem sameCoorientation_equivalence (f : ProManifold.of X ⟶ P) :
    Equivalence (TwoHalo.SameCoorientation f) :=
  ⟨sameCoorientation_refl f, sameCoorientation_symm f, sameCoorientation_trans f⟩

/-- Two cooriented presentations give one coorientation of the halation exactly when the change
of presentation carries the first coorientation to the second. -/
theorem coorientationOf_eq_iff (f : ProManifold.of X ⟶ P) {Y Y' : SmoothManifoldCat}
    (e : X.InteriorEmbedding Y) (φ : Under.mk f ≅ Under.mk e.toNbhd) (c : e.Coorientation)
    (e' : X.InteriorEmbedding Y') (φ' : Under.mk f ≅ Under.mk e'.toNbhd)
    (c' : e'.Coorientation) :
    coorientationOf f e φ c = coorientationOf f e' φ' c' ↔
      ∃ (U : e.NbhdIndex) (g : Y.ofOpens U.1 ⟶ Y'),
        e.IsInducedBy e' (φ.inv.right ≫ φ'.hom.right) U g ∧
          e.CarriesCoorientation e' U g c c' :=
  ⟨fun h => (sameCoorientation_equivalence f).eqvGen_iff.1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- In one presentation of a halation, different coorientations of the embedding are different
coorientations of the halation. -/
theorem coorientationOf_injective (f : ProManifold.of X ⟶ P) {Y : SmoothManifoldCat}
    (e : X.InteriorEmbedding Y) (φ : Under.mk f ≅ Under.mk e.toNbhd) :
    Function.Injective (coorientationOf f e φ) := by
  intro c c' h
  obtain ⟨U, g, hI, hC⟩ := (coorientationOf_eq_iff f e φ c e φ c').1 h
  have hid : φ.inv.right ≫ φ.hom.right = 𝟙 e.nbhd := congrArg CommaMorphism.right φ.inv_hom_id
  rw [hid] at hI
  exact (InteriorEmbedding.carriesCoorientation_iff_eq (fun x => hI.mfderiv_eq_id x) c c').1 hC

/-- In one presentation of a halation every coorientation of the halation is presented by a
coorientation of the embedding: the coorientations of a halation correspond one to one to the
coorientations of any embedding that presents it, whichever identification is used. -/
theorem coorientationOf_bijective (f : ProManifold.of X ⟶ P) {Y : SmoothManifoldCat}
    (e : X.InteriorEmbedding Y) (φ : Under.mk f ≅ Under.mk e.toNbhd) :
    Function.Bijective (coorientationOf f e φ) := by
  refine ⟨coorientationOf_injective f e φ, fun γ => ?_⟩
  obtain ⟨Y', e', φ', c', rfl⟩ := exists_coorientationOf f γ
  obtain ⟨U, g, hI⟩ := InteriorEmbedding.exists_isInducedBy (e := e') (e' := e)
    (φ'.inv.right ≫ φ.hom.right)
  obtain ⟨ψ, hψ⟩ := InteriorEmbedding.exists_equiv_carriesCoorientation (φ'.symm ≪≫ φ)
  exact ⟨ψ c', ((coorientationOf_eq_iff f e' φ' c' e φ (ψ c')).2
    ⟨U, g, hI, (hψ U g hI c' (ψ c')).2 rfl⟩).symm⟩

/-- An inclusion of pro-manifolds that is not a halation has no coorientation. -/
theorem isEmpty_coorientation (f : ProManifold.of X ⟶ P)
    (hf : ¬ ∃ n, IsHalationOfDim f n) : IsEmpty (TwoHalo.Coorientation f) :=
  ⟨fun γ => by
    obtain ⟨Y, e, φ, -, -⟩ := exists_coorientationOf f γ
    exact hf ⟨e.dim, Y, e, rfl, ⟨φ⟩⟩⟩

/-- A map out of the empty manifold into the line, a map of constant pro-manifolds, has no
coorientation. -/
theorem isEmpty_coorientation_constMap_bot (f : line.ofOpens ⊥ ⟶ line) :
    IsEmpty (TwoHalo.Coorientation (constMap f)) :=
  isEmpty_coorientation _ fun ⟨n, hn⟩ => not_isHalationOfDim_constMap_bot f n hn

/-- In codimension `0` every frame of a normal space is positive for every coorientation. -/
theorem orientation_eq_of_codim_eq_zero {Y : SmoothManifoldCat} (e : X.InteriorEmbedding Y)
    (h : e.codim = 0) (c : e.Coorientation) (x : X.M)
    (b : Basis (Fin e.codim) ℝ (e.normalSpace x)) : b.orientation = c.orientation x := by
  obtain ⟨U, hU, v, -, -, hb⟩ := c.exists_frame x
  obtain ⟨b₀, -, hbo⟩ := hb x (mem_of_mem_nhds hU)
  rw [← hbo]
  exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => (Fin.cast h i).elim0)

/-- A halation of codimension `0`, of the dimension of `X`, has exactly one coorientation. -/
theorem nonempty_unique_coorientation (f : ProManifold.of X ⟶ P)
    (hf : IsHalationOfDim f (finrank ℝ X.E)) : Nonempty (Unique (TwoHalo.Coorientation f)) := by
  obtain ⟨Y₀, e₀, hdim, ⟨φ₀⟩⟩ := hf
  have hcodim₀ : e₀.codim = 0 := by
    unfold InteriorEmbedding.codim
    rw [hdim]
    exact Nat.sub_self _
  refine ⟨⟨⟨coorientationOf f e₀ φ₀ (coorientationOfCodimZero e₀ hcodim₀)⟩, fun γ => ?_⟩⟩
  obtain ⟨Y, e, φ, c, rfl⟩ := exists_coorientationOf f γ
  obtain ⟨U, g, hI⟩ := InteriorEmbedding.exists_isInducedBy (e := e) (e' := e₀)
    (φ.inv.right ≫ φ₀.hom.right)
  refine (coorientationOf_eq_iff f e φ c e₀ φ₀ _).2 ⟨U, g, hI, fun x b b' _ => ?_⟩
  obtain ⟨-, U', g', -, h₁, h₂⟩ := InteriorEmbedding.exists_inverse_of_iso (φ.symm ≪≫ φ₀) hI
  have hcodim : e.codim = 0 :=
    (InteriorEmbedding.codim_eq_of_comp_eq_id e e₀ _ _ (h₁ x) (h₂ x)).trans hcodim₀
  exact ⟨fun _ => orientation_eq_of_codim_eq_zero e₀ hcodim₀ _ x b',
    fun _ => orientation_eq_of_codim_eq_zero e hcodim c x b⟩

/-- The coorientation of the halation of the `x`-axis in the plane by the normal `(0, 1)`. -/
def xAxisUp : TwoHalo.Coorientation xAxis.toNbhd :=
  coorientationOf xAxis.toNbhd xAxis (Iso.refl _) (xAxisCoorientation 1 one_ne_zero)

/-- The coorientation of the halation of the `x`-axis in the plane by the normal `(0, -1)`. -/
def xAxisDown : TwoHalo.Coorientation xAxis.toNbhd :=
  coorientationOf xAxis.toNbhd xAxis (Iso.refl _) (xAxisCoorientation (-1) (by norm_num))

/-- The normals `(0, 1)` and `(0, -1)` give two different coorientations of the halation of the
`x`-axis in the plane. -/
theorem xAxisUp_ne_xAxisDown : xAxisUp ≠ xAxisDown := fun h =>
  xAxisCoorientation_one_ne_neg_one (coorientationOf_injective _ xAxis (Iso.refl _) h)

/-- The coorientations of the `x`-axis present only these two coorientations of its halation. -/
theorem coorientationOf_xAxis_eq_or (c : xAxis.Coorientation) :
    coorientationOf xAxis.toNbhd xAxis (Iso.refl _) c = xAxisUp ∨
      coorientationOf xAxis.toNbhd xAxis (Iso.refl _) c = xAxisDown := by
  rcases eq_xAxisCoorientation_or c with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The halation of the `x`-axis in the plane has exactly two coorientations. -/
theorem eq_xAxisUp_or_eq_xAxisDown (γ : TwoHalo.Coorientation xAxis.toNbhd) :
    γ = xAxisUp ∨ γ = xAxisDown := by
  obtain ⟨c, rfl⟩ := (coorientationOf_bijective xAxis.toNbhd xAxis (Iso.refl _)).2 γ
  exact coorientationOf_xAxis_eq_or c

/-- The identification matters. The reflection induces an isomorphism `χ` of the halation of the
`x`-axis with itself, and read through it the upward normal presents the coorientation that the
downward normal presents through the identity. -/
theorem exists_iso_coorientationOf_eq_xAxisDown :
    ∃ χ : Under.mk xAxis.toNbhd ≅ Under.mk xAxis.toNbhd,
      xAxis.IsInducedBy xAxis χ.hom.right xAxis.interiorNbhd reflectionNear ∧
        coorientationOf xAxis.toNbhd xAxis χ.symm (xAxisCoorientation 1 one_ne_zero) =
          xAxisDown := by
  obtain ⟨χ, hχ⟩ := exists_iso_isInducedBy_reflectionNear
  refine ⟨χ, hχ, (coorientationOf_eq_iff _ xAxis χ.symm _ xAxis (Iso.refl _) _).2
    ⟨xAxis.interiorNbhd, reflectionNear, ?_, carriesCoorientation_reflectionNear⟩⟩
  have h : χ.symm.inv.right ≫ (Iso.refl (Under.mk xAxis.toNbhd)).hom.right = χ.hom.right :=
    Category.comp_id _
  rw [h]
  exact hχ

end Coorientation

/-! ### Inclusions of halations -/

section Inclusion

/-- A map under `X` from the neighbourhoods of `X` in `Y₁` to its neighbourhoods in `Y₂` that is
induced by an embedding of a neighbourhood of `X` in `Y₁` into the interior of `Y₂` is an
inclusion of halations. -/
theorem isInclusion_of_isInducedBy {Y₁ Y₂ : SmoothManifoldCat} (e₁ : X.InteriorEmbedding Y₁)
    (e₂ : X.InteriorEmbedding Y₂) (i₂ : e₁.nbhd ⟶ e₂.nbhd) (hi₂ : e₁.toNbhd ≫ i₂ = e₂.toNbhd)
    (U : e₁.NbhdIndex) (j : (Y₁.ofOpens U.1).InteriorEmbedding Y₂)
    (hj : e₁.IsInducedBy e₂ i₂ U j.toHom) : TwoHalo.IsInclusion e₁.toNbhd i₂ := by
  refine ⟨Y₁, Y₂, e₁, e₂, Iso.refl _, eqToIso (congrArg Under.mk hi₂), U, j, ?_⟩
  rw [refl_inv_right_comp_eqToIso_hom_right e₁.toNbhd i₂ hi₂]
  exact hj

/-- An inclusion of halations is an immersion along `X`, whatever embeddings present the two
halations: a smooth map between neighbourhoods that induces it has an injective derivative at the
points of `X`. -/
theorem injective_mfderiv_of_isInclusion {X₁ X₂ : ProManifold} {i₁ : ProManifold.of X ⟶ X₁}
    {i₂ : X₁ ⟶ X₂} (hi : TwoHalo.IsInclusion i₁ i₂) {Y₁ Y₂ : SmoothManifoldCat}
    (e₁ : X.InteriorEmbedding Y₁) (e₂ : X.InteriorEmbedding Y₂)
    (φ₁ : Under.mk i₁ ≅ Under.mk e₁.toNbhd) (φ₂ : Under.mk (i₁ ≫ i₂) ≅ Under.mk e₂.toNbhd)
    (U : e₁.NbhdIndex) (g : Y₁.ofOpens U.1 ⟶ Y₂)
    (hg : e₁.IsInducedBy e₂ (φ₁.inv.right ≫ i₂ ≫ φ₂.hom.right) U g) (x : X.M) :
    Function.Injective
      (mfderiv Y₁.I Y₂.I g.1 ⟨e₁.toFun x, U.2.1 ⟨x, rfl⟩⟩ : Y₁.E →L[ℝ] Y₂.E) := by
  obtain ⟨Z₁, Z₂, d₁, d₂, ψ₁, ψ₂, V, j, hj⟩ := hi
  -- the changes of presentation and smooth maps that induce them
  obtain ⟨A, a, ha⟩ := InteriorEmbedding.exists_isInducedBy (e := e₁) (e' := d₁)
    (φ₁.symm ≪≫ ψ₁).hom.right
  obtain ⟨haX, A', a', -, haa', -⟩ := InteriorEmbedding.exists_inverse_of_iso (φ₁.symm ≪≫ ψ₁) ha
  obtain ⟨B, b, hb⟩ := InteriorEmbedding.exists_isInducedBy (e := d₂) (e' := e₂)
    (ψ₂.symm ≪≫ φ₂).hom.right
  obtain ⟨-, B', b', -, hbb', -⟩ := InteriorEmbedding.exists_inverse_of_iso (ψ₂.symm ≪≫ φ₂) hb
  -- the composite of the three smooth maps induces the inclusion in the presentation `e₁`, `e₂`
  obtain ⟨W, m, hm, hmder⟩ := ha.exists_comp hj haX
  have hw₁ : d₁.toNbhd ≫ ψ₁.inv.right = i₁ := Under.w ψ₁.inv
  have hw₂ : (i₁ ≫ i₂) ≫ ψ₂.hom.right = d₂.toNbhd := Under.w ψ₂.hom
  have hmid : d₁.toNbhd ≫ ψ₁.inv.right ≫ i₂ ≫ ψ₂.hom.right = d₂.toNbhd := by
    rw [← Category.assoc, hw₁, ← Category.assoc, hw₂]
  have hw₀ : e₁.toNbhd ≫ (φ₁.symm ≪≫ ψ₁).hom.right = d₁.toNbhd := Under.w (φ₁.symm ≪≫ ψ₁).hom
  have hmX : ∀ y, m.1 ⟨e₁.toFun y, W.2.1 ⟨y, rfl⟩⟩ = d₂.toFun y := fun y =>
    hm.apply_emb (by rw [← Category.assoc, hw₀, hmid]) y
  obtain ⟨W', m', hm', hm'der⟩ := hm.exists_comp hb hmX
  have hψ₁ : ψ₁.hom.right ≫ ψ₁.inv.right = 𝟙 _ := congrArg CommaMorphism.right ψ₁.hom_inv_id
  have hψ₂ : ψ₂.hom.right ≫ ψ₂.inv.right = 𝟙 _ := congrArg CommaMorphism.right ψ₂.hom_inv_id
  have hcomp : ((φ₁.symm ≪≫ ψ₁).hom.right ≫ ψ₁.inv.right ≫ i₂ ≫ ψ₂.hom.right) ≫
      (ψ₂.symm ≪≫ φ₂).hom.right = φ₁.inv.right ≫ i₂ ≫ φ₂.hom.right := by
    change ((φ₁.inv.right ≫ ψ₁.hom.right) ≫ ψ₁.inv.right ≫ i₂ ≫ ψ₂.hom.right) ≫
      ψ₂.inv.right ≫ φ₂.hom.right = _
    simp only [Category.assoc]
    rw [reassoc_of% hψ₁, reassoc_of% hψ₂]
  rw [hcomp] at hm'
  obtain ⟨W'', hW''U, hW''W', heq⟩ := hg.exists_eqOn hm'
  have hder := InteriorEmbedding.mfderiv_eq_of_eqOn hW''U hW''W' g m' heq (e₁.toFun x)
    (W''.2.1 ⟨x, rfl⟩)
  rw [hder, hm'der x, hmder x]
  have ha_inj : Function.Injective
      (mfderiv Y₁.I Z₁.I a.1 ⟨e₁.toFun x, A.2.1 ⟨x, rfl⟩⟩ : Y₁.E →L[ℝ] Z₁.E) :=
    Function.LeftInverse.injective (g := (mfderiv Z₁.I Y₁.I a'.1 ⟨d₁.toFun x, A'.2.1 ⟨x, rfl⟩⟩ :
      Z₁.E →L[ℝ] Y₁.E)) fun v => DFunLike.congr_fun (haa' x) v
  have hb_inj : Function.Injective
      (mfderiv Z₂.I Y₂.I b.1 ⟨d₂.toFun x, B.2.1 ⟨x, rfl⟩⟩ : Z₂.E →L[ℝ] Y₂.E) :=
    Function.LeftInverse.injective (g := (mfderiv Y₂.I Z₂.I b'.1 ⟨e₂.toFun x, B'.2.1 ⟨x, rfl⟩⟩ :
      Y₂.E →L[ℝ] Z₂.E)) fun v => DFunLike.congr_fun (hbb' x) v
  have hj_inj : Function.Injective
      (mfderiv Z₁.I Z₂.I j.toHom.1 ⟨d₁.toFun x, V.2.1 ⟨x, rfl⟩⟩ : Z₁.E →L[ℝ] Z₂.E) :=
    injective_mfderiv j ⟨d₁.toFun x, V.2.1 ⟨x, rfl⟩⟩
  exact hb_inj.comp (hj_inj.comp ha_inj)

/-- The origin of the line is a halation of dimension `1` of the point. -/
theorem isHalationOfDim_origin :
    IsHalationOfDim HalationModels.origin.toNbhd 1 :=
  ⟨HalationModels.line, HalationModels.origin, HalationModels.dim_origin, ⟨Iso.refl _⟩⟩

/-- The origin of the plane is a halation of dimension `2` of the point. -/
theorem isHalationOfDim_originPlane :
    IsHalationOfDim HalationModels.originPlane.toNbhd 2 :=
  ⟨HalationModels.plane, HalationModels.originPlane, HalationModels.dim_originPlane,
    ⟨Iso.refl _⟩⟩

/-- The germ at the origin of the `x`-axis `t ↦ (t, 0)` is an inclusion of the halation of the
point in the line into its halation in the plane. -/
theorem isInclusion_pointToPlane :
    TwoHalo.IsInclusion HalationModels.origin.toNbhd HalationModels.pointToPlane :=
  isInclusion_of_isInducedBy HalationModels.origin HalationModels.originPlane
    HalationModels.pointToPlane HalationModels.pointToPlane_spec
    HalationModels.origin.interiorNbhd (xAxisOn HalationModels.origin.interiorNbhd.1)
    HalationModels.isInducedBy_pointToPlane

/-- The collapsed chain `pt ⊆ (ℝ, 0) → (ℝ², 0)`, whose second map is the germ of the constant map
`t ↦ (0, 0)`, has everything of a 2-halo over the point but the inclusion: its second map is a
map of pro-manifolds under the point, the point is a halation of dimension `1` in the first and
of dimension `2` in the second pro-manifold, and both halations have coorientations. -/
theorem collapse_chain :
    IsHalationOfDim HalationModels.origin.toNbhd 1 ∧
      IsHalationOfDim (HalationModels.origin.toNbhd ≫ HalationModels.collapse) 2 ∧
      Nonempty (TwoHalo.Coorientation HalationModels.origin.toNbhd) ∧
      Nonempty (TwoHalo.Coorientation (HalationModels.origin.toNbhd ≫ HalationModels.collapse)) :=
  ⟨isHalationOfDim_origin, HalationModels.collapse_spec.symm ▸ isHalationOfDim_originPlane,
    ⟨coorientationOf _ HalationModels.origin (Iso.refl _)
      (HalationModels.originCoorientation 1 one_ne_zero)⟩,
    ⟨coorientationOf _ HalationModels.originPlane
      (eqToIso (congrArg Under.mk HalationModels.collapse_spec))
      (HalationModels.originPlaneCoorientation 1 one_ne_zero)⟩⟩

/-- The collapsed chain is not an inclusion of halations: the constant map has derivative `0`. -/
theorem not_isInclusion_collapse :
    ¬ TwoHalo.IsInclusion HalationModels.origin.toNbhd HalationModels.collapse := fun h => by
  have hind : HalationModels.origin.IsInducedBy HalationModels.originPlane
      ((Iso.refl (Under.mk HalationModels.origin.toNbhd)).inv.right ≫ HalationModels.collapse ≫
        (eqToIso (congrArg Under.mk HalationModels.collapse_spec)).hom.right)
      HalationModels.origin.interiorNbhd HalationModels.collapseGerm := by
    rw [refl_inv_right_comp_eqToIso_hom_right _ _ HalationModels.collapse_spec]
    exact HalationModels.isInducedBy_collapse
  have hinj := injective_mfderiv_of_isInclusion h HalationModels.origin HalationModels.originPlane
    (Iso.refl _) (eqToIso (congrArg Under.mk HalationModels.collapse_spec))
    HalationModels.origin.interiorNbhd HalationModels.collapseGerm hind (0 : HalationModels.point.M)
  rw [HalationModels.mfderiv_collapseGerm] at hinj
  exact one_ne_zero (α := ℝ) (hinj (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) rfl)

end Inclusion

/-! ### 2-halos -/

section Halo

/-- The halation of dimension `2` of a 2-halo. -/
def outer : ProManifold.TwoHalo X → Under (ProManifold.of X)
  | .ofLt _ _ _ i₁ i₂ _ _ _ _ _ => Under.mk (i₁ ≫ i₂)
  | .ofEq _ _ i₂ _ _ => Under.mk i₂

/-- The smallest halation of a 2-halo: of dimension `1` over a manifold of dimension below
`2`. -/
def inner : ProManifold.TwoHalo X → Under (ProManifold.of X)
  | .ofLt _ _ _ i₁ _ _ _ _ _ _ => Under.mk i₁
  | .ofEq _ _ i₂ _ _ => Under.mk i₂

/-- The coorientation of the halation of dimension `2` of a 2-halo. -/
def outerCoorientation : (t : ProManifold.TwoHalo X) → TwoHalo.Coorientation (outer t).hom
  | .ofLt _ _ _ _ _ _ _ _ _ c₂ => c₂
  | .ofEq _ _ _ _ c₂ => c₂

/-- The coorientation of the smallest halation of a 2-halo. -/
def innerCoorientation : (t : ProManifold.TwoHalo X) → TwoHalo.Coorientation (inner t).hom
  | .ofLt _ _ _ _ _ _ _ _ c₁ _ => c₁
  | .ofEq _ _ _ _ c₂ => c₂

/-- The map between the two halations of a 2-halo: the inclusion `X̂₁ ⊆ X̂₂` over a manifold of
dimension below `2`, and the identity over a surface, where the two halations are one. -/
def middle : (t : ProManifold.TwoHalo X) → ((inner t).right ⟶ (outer t).right)
  | .ofLt _ _ _ _ i₂ _ _ _ _ _ => i₂
  | .ofEq _ _ _ _ _ => 𝟙 _

/-- The largest halation of a 2-halo has dimension `2`. -/
theorem isHalationOfDim_outer (t : ProManifold.TwoHalo X) : IsHalationOfDim (outer t).hom 2 := by
  rcases t with ⟨-, -, -, -, -, -, h₂, -, -, -⟩ | ⟨-, -, -, h₂, -⟩
  · exact h₂
  · exact h₂

/-- Over a manifold of dimension below `2` the smallest halation of a 2-halo has dimension
`1`. -/
theorem isHalationOfDim_inner (t : ProManifold.TwoHalo X) (h : finrank ℝ X.E < 2) :
    IsHalationOfDim (inner t).hom 1 := by
  rcases t with ⟨-, -, -, -, -, h₁, -, -, -, -⟩ | ⟨h', -, -, -, -⟩
  · exact h₁
  · omega

/-- A 2-halo over a surface is a single halation. -/
theorem inner_eq_outer (t : ProManifold.TwoHalo X) (h : finrank ℝ X.E = 2) : inner t = outer t := by
  rcases t with ⟨h', -, -, -, -, -, -, -, -, -⟩ | ⟨-, -, -, -, -⟩
  · omega
  · rfl

/-- The halations of a 2-halo form a chain: a map of pro-manifolds under `X`. -/
theorem nonempty_hom_inner_outer (t : ProManifold.TwoHalo X) : Nonempty (inner t ⟶ outer t) := by
  rcases t with ⟨-, -, -, i₁, i₂, -, -, -, -, -⟩ | ⟨-, -, -, -, -⟩
  · exact ⟨Under.homMk i₂ rfl⟩
  · exact ⟨𝟙 _⟩

/-- Over a nonempty manifold of dimension below `2` the two halations of a 2-halo are not
isomorphic: their dimensions are `1` and `2`. -/
theorem isEmpty_iso_inner_outer [Nonempty X.M] (t : ProManifold.TwoHalo X) (h : finrank ℝ X.E < 2) :
    IsEmpty (inner t ≅ outer t) :=
  ⟨fun φ => by
    have h1 : IsHalationOfDim (outer t).hom 1 :=
      isHalationOfDim_of_iso (f := (inner t).hom) (g := (outer t).hom) φ
        (isHalationOfDim_inner t h)
    exact absurd (isHalationOfDim_unique _ h1 (isHalationOfDim_outer t)) (by norm_num)⟩

/-- Over a nonempty manifold of dimension below `2`, a 2-halo is a chain `X ⊆ X̂₁ ⊆ X̂₂` of a
halation of dimension `1` and a halation of dimension `2`, which are not isomorphic over `X`, and
the map between them is an inclusion of halations. -/
theorem exists_eq_ofLt [Nonempty X.M] (t : ProManifold.TwoHalo X) (h : finrank ℝ X.E < 2) :
    ∃ (X₁ X₂ : ProManifold) (i₁ : ProManifold.of X ⟶ X₁) (i₂ : X₁ ⟶ X₂)
      (h₁ : IsHalationOfDim i₁ 1) (h₂ : IsHalationOfDim (i₁ ≫ i₂) 2)
      (hi : TwoHalo.IsInclusion i₁ i₂)
      (c₁ : TwoHalo.Coorientation i₁) (c₂ : TwoHalo.Coorientation (i₁ ≫ i₂)),
      t = .ofLt h X₁ X₂ i₁ i₂ h₁ h₂ hi c₁ c₂ ∧ IsEmpty (Under.mk i₁ ≅ Under.mk (i₁ ≫ i₂)) := by
  rcases t with ⟨-, X₁, X₂, i₁, i₂, h₁, h₂, hi, c₁, c₂⟩ | ⟨h', -, -, -, -⟩
  · exact ⟨X₁, X₂, i₁, i₂, h₁, h₂, hi, c₁, c₂, rfl, ⟨fun φ =>
      absurd (isHalationOfDim_unique _ (isHalationOfDim_of_iso φ h₁) h₂) (by norm_num)⟩⟩
  · omega

/-- A manifold of dimension above `2` has no 2-halo. -/
theorem isEmpty_twoHalo_of_lt (X : SmoothManifoldCat) (h : 2 < finrank ℝ X.E) :
    IsEmpty (ProManifold.TwoHalo X) :=
  ⟨fun t => by
    rcases t with ⟨h', -, -, -, -, -, -, -, -, -⟩ | ⟨h', -, -, -, -⟩
    · omega
    · omega⟩

/-- A manifold with a 2-halo has dimension at most `2`. -/
theorem finrank_le_two (t : ProManifold.TwoHalo X) : finrank ℝ X.E ≤ 2 := by
  by_contra h
  exact (isEmpty_twoHalo_of_lt X (by omega)).false t

/-- Euclidean space of dimension `3`. -/
abbrev space : SmoothManifoldCat where
  E := EuclideanSpace ℝ (Fin 3)
  H := EuclideanSpace ℝ (Fin 3)
  I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
  M := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of dimension `3` has no 2-halo. -/
theorem isEmpty_twoHalo_space : IsEmpty (ProManifold.TwoHalo space) :=
  isEmpty_twoHalo_of_lt space (by simp)

/-- The line in itself is a halation of dimension `1`. -/
theorem isHalationOfDim_lineSelf : IsHalationOfDim lineSelf.toNbhd 1 :=
  ⟨line, lineSelf, dim_origin, ⟨Iso.refl _⟩⟩

/-- The `x`-axis in the plane is a halation of dimension `2`. -/
theorem isHalationOfDim_xAxis : IsHalationOfDim xAxis.toNbhd 2 :=
  ⟨plane, xAxis, dim_xAxis, ⟨Iso.refl _⟩⟩

/-- The plane in itself is a halation of dimension `2`. -/
theorem isHalationOfDim_planeSelf : IsHalationOfDim planeSelf.toNbhd 2 :=
  ⟨plane, planeSelf, dim_xAxis, ⟨Iso.refl _⟩⟩

/-- The `x`-axis, an embedding of the whole line into the plane, induces a map under the line from
the neighbourhoods of the line in itself to its neighbourhoods in the plane. -/
theorem exists_lineToPlane :
    ∃ φ : lineSelf.nbhd ⟶ xAxis.nbhd, lineSelf.toNbhd ≫ φ = xAxis.toNbhd ∧
      lineSelf.IsInducedBy xAxis φ lineTop (xAxisOn ⊤).toHom :=
  InteriorEmbedding.exists_hom_isInducedBy lineSelf xAxis lineTop (xAxisOn ⊤).toHom fun _ => rfl

/-- The inclusion of the neighbourhoods of the line in itself into its neighbourhoods in the
plane. -/
def lineToPlane : lineSelf.nbhd ⟶ xAxis.nbhd :=
  exists_lineToPlane.choose

/-- The inclusion of the neighbourhoods of the line in itself into its neighbourhoods in the
plane is a map under the line. -/
theorem lineToPlane_spec : lineSelf.toNbhd ≫ lineToPlane = xAxis.toNbhd :=
  exists_lineToPlane.choose_spec.1

/-- The inclusion of the neighbourhoods of the line in itself into its neighbourhoods in the
plane is an inclusion of halations: the `x`-axis induces it. -/
theorem isInclusion_lineToPlane : TwoHalo.IsInclusion lineSelf.toNbhd lineToPlane :=
  isInclusion_of_isInducedBy lineSelf xAxis lineToPlane lineToPlane_spec lineTop (xAxisOn ⊤)
    exists_lineToPlane.choose_spec.2

/-- The 2-halo `ℝ ⊆ ℝ ⊆ ℝ²` over the line whose halation of dimension `2`, the `x`-axis of the
plane, is cooriented by the normal `(0, s)`. -/
def lineHalo (s : ℝ) (hs : s ≠ 0) : ProManifold.TwoHalo line :=
  .ofLt (by simp) lineSelf.nbhd xAxis.nbhd lineSelf.toNbhd lineToPlane
    isHalationOfDim_lineSelf
    (lineToPlane_spec.symm ▸ isHalationOfDim_xAxis)
    isInclusion_lineToPlane
    (coorientationOf _ lineSelf (Iso.refl _) (coorientationOfCodimZero lineSelf codim_lineSelf))
    (coorientationOf _ xAxis (eqToIso (congrArg Under.mk lineToPlane_spec))
      (xAxisCoorientation s hs))

/-- The haloed line has the `x`-axis of the plane as its halation of dimension `2`. -/
theorem outer_lineHalo (s : ℝ) (hs : s ≠ 0) : outer (lineHalo s hs) = Under.mk xAxis.toNbhd :=
  congrArg Under.mk lineToPlane_spec

/-- The haloed line is cooriented by the normal `(0, s)` of the `x`-axis. -/
theorem outerCoorientation_lineHalo (s : ℝ) (hs : s ≠ 0) :
    outerCoorientation (lineHalo s hs) = coorientationOf _ xAxis
      (eqToIso (congrArg Under.mk lineToPlane_spec)) (xAxisCoorientation s hs) :=
  rfl

/-- The normals `(0, 1)` and `(0, -1)` give two different 2-halos on one chain `ℝ ⊆ ℝ ⊆ ℝ²`. -/
theorem lineHalo_one_ne_lineHalo_neg_one :
    lineHalo 1 one_ne_zero ≠ lineHalo (-1) (by norm_num) := fun h =>
  xAxisCoorientation_one_ne_neg_one (coorientationOf_injective _ xAxis _ (eq_of_heq (Sigma.mk.inj
    (congrArg (fun t : ProManifold.TwoHalo line => (⟨outer t, outerCoorientation t⟩ :
      Σ A : Under (ProManifold.of line), TwoHalo.Coorientation A.hom)) h)).2))

/-- The real line has a 2-halo. -/
theorem nonempty_twoHalo_line : Nonempty (ProManifold.TwoHalo HalationModels.line) :=
  ⟨lineHalo 1 one_ne_zero⟩

/-- The 2-halo of the plane: its halation of dimension `2` in itself. -/
def planeHalo : ProManifold.TwoHalo plane :=
  .ofEq (by simp) planeSelf.nbhd planeSelf.toNbhd isHalationOfDim_planeSelf
    (coorientationOf _ planeSelf (Iso.refl _) (coorientationOfCodimZero planeSelf codim_planeSelf))

/-- The plane has a 2-halo. -/
theorem nonempty_twoHalo_plane : Nonempty (ProManifold.TwoHalo plane) :=
  ⟨planeHalo⟩

/-- The halation of dimension `2` of a 2-halo presented by embeddings. -/
def presentedOuter : X.TwoHalo → CoorientedHalation X 2
  | .ofLt _ _ h₂ _ _ _ => h₂
  | .ofEq _ h₂ => h₂

/-- The smallest halation of a 2-halo presented by embeddings, with its dimension: `1` over a
manifold of dimension below `2`, and `2` over a surface. -/
def presentedInner : X.TwoHalo → Σ n, CoorientedHalation X n
  | .ofLt _ h₁ _ _ _ _ => ⟨1, h₁⟩
  | .ofEq _ h₂ => ⟨2, h₂⟩

/-- A map of pro-manifolds between the two halations of a 2-halo presented by embeddings *is the
inclusion of the presentation*: over a manifold of dimension below `2` it is induced by the
embedding of the presentation, of a neighbourhood of `X` in `Y₁` into `Y₂`, and over a surface,
where the two halations are one, it is the identity. -/
def IsPresentedInclusion : (t : X.TwoHalo) →
    ((presentedInner t).2.emb.nbhd ⟶ (presentedOuter t).emb.nbhd) → Prop
  | .ofLt _ h₁ h₂ U₁ incl _, ψ => h₁.emb.IsInducedBy h₂.emb ψ U₁ incl.toHom
  | .ofEq _ _, ψ => ψ = 𝟙 _

/-- A 2-halo presented by embeddings gives a 2-halo, with the two halations of the presentation,
the inclusion between them and their coorientations. -/
theorem exists_twoHalo_of_presented (t : X.TwoHalo) :
    ∃ (T : ProManifold.TwoHalo X)
      (φ₁ : Under.mk (inner T).hom ≅ Under.mk (presentedInner t).2.emb.toNbhd)
      (φ₂ : Under.mk (outer T).hom ≅ Under.mk (presentedOuter t).emb.toNbhd),
      IsPresentedInclusion t (φ₁.inv.right ≫ middle T ≫ φ₂.hom.right) ∧
        innerCoorientation T =
          coorientationOf _ (presentedInner t).2.emb φ₁ (presentedInner t).2.coorientation ∧
        outerCoorientation T =
          coorientationOf _ (presentedOuter t).emb φ₂ (presentedOuter t).coorientation := by
  rcases t with ⟨h, h₁, h₂, U₁, incl, hincl⟩ | ⟨h, h₂⟩
  · obtain ⟨i₂, hi₂, hind⟩ :=
      InteriorEmbedding.exists_hom_isInducedBy h₁.emb h₂.emb U₁ incl.toHom hincl
    refine ⟨.ofLt h h₁.emb.nbhd h₂.emb.nbhd h₁.emb.toNbhd i₂
      (isHalationOfDim_of_coorientedHalation h₁)
      (hi₂ ▸ isHalationOfDim_of_coorientedHalation h₂)
      (isInclusion_of_isInducedBy h₁.emb h₂.emb i₂ hi₂ U₁ incl hind)
      (coorientationOf _ h₁.emb (Iso.refl _) h₁.coorientation)
      (coorientationOf _ h₂.emb (eqToIso (congrArg Under.mk hi₂)) h₂.coorientation),
      Iso.refl _, eqToIso (congrArg Under.mk hi₂), ?_, rfl, rfl⟩
    change h₁.emb.IsInducedBy h₂.emb ((Iso.refl (Under.mk h₁.emb.toNbhd)).inv.right ≫ i₂ ≫
      (eqToIso (congrArg Under.mk hi₂)).hom.right) U₁ incl.toHom
    rw [refl_inv_right_comp_eqToIso_hom_right h₁.emb.toNbhd i₂ hi₂]
    exact hind
  · refine ⟨.ofEq h h₂.emb.nbhd h₂.emb.toNbhd (isHalationOfDim_of_coorientedHalation h₂)
      (coorientationOf _ h₂.emb (Iso.refl _) h₂.coorientation), Iso.refl _, Iso.refl _, ?_,
      rfl, rfl⟩
    change (Iso.refl (Under.mk h₂.emb.toNbhd)).inv.right ≫ 𝟙 _ ≫
      (Iso.refl (Under.mk h₂.emb.toNbhd)).hom.right = 𝟙 _
    rw [Category.id_comp]
    exact congrArg CommaMorphism.right (Iso.refl (Under.mk h₂.emb.toNbhd)).inv_hom_id

/-- Conversely, every 2-halo over a nonempty manifold is presented by embeddings, with its two
halations, the inclusion between them and their coorientations: the 2-halos presented by
embeddings are the presentations of the 2-halos. -/
theorem exists_presented_of_twoHalo [Nonempty X.M] (T : ProManifold.TwoHalo X) :
    ∃ (t : X.TwoHalo)
      (φ₁ : Under.mk (inner T).hom ≅ Under.mk (presentedInner t).2.emb.toNbhd)
      (φ₂ : Under.mk (outer T).hom ≅ Under.mk (presentedOuter t).emb.toNbhd),
      IsPresentedInclusion t (φ₁.inv.right ≫ middle T ≫ φ₂.hom.right) ∧
        innerCoorientation T =
          coorientationOf _ (presentedInner t).2.emb φ₁ (presentedInner t).2.coorientation ∧
        outerCoorientation T =
          coorientationOf _ (presentedOuter t).emb φ₂ (presentedOuter t).coorientation := by
  rcases T with ⟨h, X₁, X₂, i₁, i₂, h₁, h₂, hi, c₁, c₂⟩ | ⟨h, X₂, i₂, h₂, c₂⟩
  · obtain ⟨Y₁, Y₂, e₁, e₂, φ₁, φ₂, U, j, hind⟩ := hi
    have hd₁ : e₁.dim = 1 := isHalationOfDim_unique i₁ ⟨Y₁, e₁, rfl, ⟨φ₁⟩⟩ h₁
    have hd₂ : e₂.dim = 2 := isHalationOfDim_unique (i₁ ≫ i₂) ⟨Y₂, e₂, rfl, ⟨φ₂⟩⟩ h₂
    obtain ⟨c₁', rfl⟩ := (coorientationOf_bijective i₁ e₁ φ₁).2 c₁
    obtain ⟨c₂', rfl⟩ := (coorientationOf_bijective (i₁ ≫ i₂) e₂ φ₂).2 c₂
    have hχ : e₁.toNbhd ≫ φ₁.inv.right ≫ i₂ ≫ φ₂.hom.right = e₂.toNbhd := by
      have w₁ : e₁.toNbhd ≫ φ₁.inv.right = i₁ := Under.w φ₁.inv
      have w₂ : (i₁ ≫ i₂) ≫ φ₂.hom.right = e₂.toNbhd := Under.w φ₂.hom
      rw [← Category.assoc, w₁, ← Category.assoc, w₂]
    exact ⟨.ofLt h ⟨Y₁, e₁, hd₁, c₁'⟩ ⟨Y₂, e₂, hd₂, c₂'⟩ U j fun x => hind.apply_emb hχ x,
      φ₁, φ₂, hind, rfl, rfl⟩
  · obtain ⟨Y, e, hd, ⟨φ⟩⟩ := h₂
    obtain ⟨c', rfl⟩ := (coorientationOf_bijective i₂ e φ).2 c₂
    refine ⟨.ofEq h ⟨Y, e, hd, c'⟩, φ, φ, ?_, rfl, rfl⟩
    change φ.inv.right ≫ 𝟙 _ ≫ φ.hom.right = 𝟙 _
    rw [Category.id_comp]
    exact congrArg CommaMorphism.right φ.inv_hom_id

/-- The 2-halo `pt ⊆ (ℝ, 0) ⊆ (ℝ², 0)` over the point: the origin of the line, cooriented by the
normal `s₁`, inside the origin of the plane, cooriented by the frame `((1, 0), (0, s₂))`. -/
def pointHalo (s₁ s₂ : ℝ) (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) :
    ProManifold.TwoHalo HalationModels.point :=
  .ofLt (by simp) HalationModels.origin.nbhd HalationModels.originPlane.nbhd
    HalationModels.origin.toNbhd HalationModels.pointToPlane
    isHalationOfDim_origin
    (HalationModels.pointToPlane_spec.symm ▸ isHalationOfDim_originPlane)
    isInclusion_pointToPlane
    (coorientationOf _ HalationModels.origin (Iso.refl _)
      (HalationModels.originCoorientation s₁ h₁))
    (coorientationOf _ HalationModels.originPlane
      (eqToIso (congrArg Under.mk HalationModels.pointToPlane_spec))
      (HalationModels.originPlaneCoorientation s₂ h₂))

/-- The two normals `1` and `-1` of the origin of the line give different 2-halos over the point,
whatever the frames of the origin of the plane. -/
theorem pointHalo_one_ne_pointHalo_neg_one_left (s₂ s₂' : ℝ) (h₂ : s₂ ≠ 0) (h₂' : s₂' ≠ 0) :
    pointHalo 1 s₂ one_ne_zero h₂ ≠ pointHalo (-1) s₂' (by norm_num) h₂' := fun h =>
  HalationModels.originCoorientation_one_ne_neg_one (coorientationOf_injective _
    HalationModels.origin _ (eq_of_heq (Sigma.mk.inj
      (congrArg (fun t : ProManifold.TwoHalo HalationModels.point =>
        (⟨inner t, innerCoorientation t⟩ :
          Σ A : Under (ProManifold.of HalationModels.point), TwoHalo.Coorientation A.hom))
        h)).2))

/-- The two frames `((1, 0), (0, 1))` and `((1, 0), (0, -1))` of the origin of the plane give
different 2-halos over the point, whatever the normals of the origin of the line. -/
theorem pointHalo_one_ne_pointHalo_neg_one_right (s₁ s₁' : ℝ) (h₁ : s₁ ≠ 0) (h₁' : s₁' ≠ 0) :
    pointHalo s₁ 1 h₁ one_ne_zero ≠ pointHalo s₁' (-1) h₁' (by norm_num) := fun h =>
  HalationModels.originPlaneCoorientation_one_ne_neg_one (coorientationOf_injective _
    HalationModels.originPlane _ (eq_of_heq (Sigma.mk.inj
      (congrArg (fun t : ProManifold.TwoHalo HalationModels.point =>
        (⟨outer t, outerCoorientation t⟩ :
          Σ A : Under (ProManifold.of HalationModels.point), TwoHalo.Coorientation A.hom))
        h)).2))

/-- The point has a 2-halo. -/
theorem nonempty_twoHalo_point : Nonempty (ProManifold.TwoHalo HalationModels.point) :=
  ⟨pointHalo 1 1 one_ne_zero one_ne_zero⟩

/-- The source's compact manifolds, in both clauses: the point, a compact manifold of dimension
below `2`, has a 2-halo, and so has the sphere `S²`, a compact surface. -/
theorem nonempty_twoHalo_of_compact :
    (CompactSpace HalationModels.point.M ∧ finrank ℝ HalationModels.point.E < 2 ∧
        Nonempty (ProManifold.TwoHalo HalationModels.point)) ∧
      CompactSpace sphere.M ∧ finrank ℝ sphere.E = 2 ∧
        Nonempty (ProManifold.TwoHalo sphere) := by
  obtain ⟨t⟩ := HalationChecks.nonempty_twoHalo_sphere
  obtain ⟨T, -⟩ := exists_twoHalo_of_presented t
  exact ⟨⟨inferInstance, by simp, nonempty_twoHalo_point⟩, compactSpace_sphere, by simp, ⟨T⟩⟩

end Halo

/-! ### Haloed manifolds -/

section Haloed

/-- The haloed line `ℝ ⊆ ℝ ⊆ ℝ²`, cooriented by the normal `(0, 1)`. -/
def haloedLineUp : ProManifold.HaloedManifold :=
  ⟨line, lineHalo 1 one_ne_zero⟩

/-- The haloed plane. -/
def haloedPlaneSelf : ProManifold.HaloedManifold :=
  ⟨plane, planeHalo⟩

/-- The haloed line `ℝ ⊆ ℝ ⊆ ℝ²`, cooriented by the normal `(0, -1)`. -/
def haloedLineDown : ProManifold.HaloedManifold :=
  ⟨line, lineHalo (-1) (by norm_num)⟩

/-- The two coorientations of the `x`-axis make the line a haloed manifold in two ways. -/
theorem haloedLineUp_ne_haloedLineDown : haloedLineUp ≠ haloedLineDown := fun h =>
  lineHalo_one_ne_lineHalo_neg_one (eq_of_heq (ProManifold.HaloedManifold.mk.inj h).2)

/-- The manifold does not determine a haloed manifold: a 2-halo is a datum, and one manifold, the
line, carries two haloed manifolds. -/
theorem exists_haloedManifold_ne :
    ∃ M N : ProManifold.HaloedManifold, M.X = N.X ∧ M ≠ N :=
  ⟨haloedLineUp, haloedLineDown, rfl, haloedLineUp_ne_haloedLineDown⟩

/-- The haloed point `pt ⊆ (ℝ, 0) ⊆ (ℝ², 0)`, cooriented by the normal `s₁` of the origin in the
line and by the frame `((1, 0), (0, s₂))` of the origin in the plane. -/
def haloedPoint (s₁ s₂ : ℝ) (h₁ : s₁ ≠ 0) (h₂ : s₂ ≠ 0) : ProManifold.HaloedManifold :=
  ⟨HalationModels.point, pointHalo s₁ s₂ h₁ h₂⟩

/-- Haloed points with the normals `1` and `-1` of the origin in the line are different. -/
theorem haloedPoint_one_ne_haloedPoint_neg_one_left (s₂ s₂' : ℝ) (h₂ : s₂ ≠ 0) (h₂' : s₂' ≠ 0) :
    haloedPoint 1 s₂ one_ne_zero h₂ ≠ haloedPoint (-1) s₂' (by norm_num) h₂' := fun h =>
  pointHalo_one_ne_pointHalo_neg_one_left s₂ s₂' h₂ h₂'
    (eq_of_heq (ProManifold.HaloedManifold.mk.inj h).2)

/-- Haloed points with the frames `((1, 0), (0, 1))` and `((1, 0), (0, -1))` of the origin in the
plane are different. -/
theorem haloedPoint_one_ne_haloedPoint_neg_one_right (s₁ s₁' : ℝ) (h₁ : s₁ ≠ 0)
    (h₁' : s₁' ≠ 0) :
    haloedPoint s₁ 1 h₁ one_ne_zero ≠ haloedPoint s₁' (-1) h₁' (by norm_num) := fun h =>
  pointHalo_one_ne_pointHalo_neg_one_right s₁ s₁' h₁ h₁'
    (eq_of_heq (ProManifold.HaloedManifold.mk.inj h).2)

/-- The manifold of a haloed manifold has dimension at most `2`. -/
theorem finrank_le_two_of_haloed (M : ProManifold.HaloedManifold) : finrank ℝ M.X.E ≤ 2 :=
  finrank_le_two M.halo

/-- No haloed manifold has Euclidean space of dimension `3` as its manifold. -/
theorem not_exists_haloed_space : ¬ ∃ N : ProManifold.HaloedManifold, N.X = space := by
  rintro ⟨N, hN⟩
  exact isEmpty_twoHalo_space.false (hN ▸ N.halo)

/-- A manifold with a 2-halo presented by embeddings gives a haloed manifold on the same
manifold, with the two halations of the presentation, the inclusion between them and their
coorientations. -/
theorem exists_haloed_of_presented {X : SmoothManifoldCat} (t : X.TwoHalo) :
    ∃ (N : ProManifold.HaloedManifold) (T : ProManifold.TwoHalo X)
      (φ₁ : Under.mk (inner T).hom ≅ Under.mk (presentedInner t).2.emb.toNbhd)
      (φ₂ : Under.mk (outer T).hom ≅ Under.mk (presentedOuter t).emb.toNbhd),
      N = ⟨X, T⟩ ∧ IsPresentedInclusion t (φ₁.inv.right ≫ middle T ≫ φ₂.hom.right) ∧
        innerCoorientation T = coorientationOf _ (presentedInner t).2.emb φ₁
          (presentedInner t).2.coorientation ∧
        outerCoorientation T = coorientationOf _ (presentedOuter t).emb φ₂
          (presentedOuter t).coorientation := by
  obtain ⟨T, φ₁, φ₂, hm, h₁, h₂⟩ := exists_twoHalo_of_presented t
  exact ⟨⟨X, T⟩, T, φ₁, φ₂, rfl, hm, h₁, h₂⟩

end Haloed

end TwoHaloChecks

end
