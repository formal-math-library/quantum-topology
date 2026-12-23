/-
The cocone of the values of a diagram on the nerve of a category.
-/
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.ImageReading
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.TriangleReading

/-!
# The cocone of the values of a diagram

A diagram on the nerve of a category `D` sends the cocones in `D` to cocones in the bicategory.

* `ComparisonTheorems.TCPresentation.valueCocone c X`: the cocone of the values of `X` at `c`.
* `ComparisonTheorems.TCPresentation.isReadAs_valueCocone`: it is the reading of the composite of the maps
  of `c` and `X`.
-/

universe u v w w₁ w₂ w₃

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open InfinityCat Limits

namespace ComparisonTheorems.TCPresentation

section

variable {D : Type u} [Category.{v} D]

/-- Triangles of the nerve with the same edges are equal. -/
theorem eq_mk₂ {a b c : D} {f : a ⟶ b} {g : b ⟶ c} {s : (nerve D) _⦋2⦌}
    (h₂ : (nerve D).δ 2 s = ComposableArrows.mk₁ f)
    (h₀ : (nerve D).δ 0 s = ComposableArrows.mk₁ g) :
    ComposableArrows.mk₂ f g = s :=
  nerve_ext_two ((nerve.δ₂_two _).trans h₂.symm) ((nerve.δ₂_zero _).trans h₀.symm)

/-- Four triangles of the nerve of a category with common edges are the faces of a tetrahedron. -/
theorem areFaces_nerve {a b c d : (nerve D) _⦋0⦌} {ab : Edge a b} {bc : Edge b c} {cd : Edge c d}
    {ac : Edge a c} {bd : Edge b d} {ad : Edge a d} (t₀ : Edge.CompStruct bc cd bd)
    (t₁ : Edge.CompStruct ac cd ad) (t₂ : Edge.CompStruct ab bd ad)
    (t₃ : Edge.CompStruct ab bc ac) : AreFaces t₀ t₁ t₂ t₃ := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
  obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective d
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective ab
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective bc
  obtain ⟨h, rfl⟩ := nerve.edgeMk_surjective cd
  obtain ⟨k, rfl⟩ := nerve.edgeMk_surjective ac
  obtain ⟨l, rfl⟩ := nerve.edgeMk_surjective bd
  obtain ⟨m, rfl⟩ := nerve.edgeMk_surjective ad
  obtain rfl := (nerve.nonempty_compStruct_iff _ _ _).1 ⟨t₃⟩
  obtain rfl := (nerve.nonempty_compStruct_iff _ _ _).1 ⟨t₀⟩
  refine ⟨ComposableArrows.mk₃ f g h, Eq.trans ?_ (eq_mk₂ t₀.d₂ t₀.d₀),
    Eq.trans ?_ (eq_mk₂ t₁.d₂ t₁.d₀), Eq.trans ?_ (eq_mk₂ t₂.d₂ t₂.d₀),
    Eq.trans ?_ (eq_mk₂ t₃.d₂ t₃.d₀)⟩ <;> exact ComposableArrows.ext₂_of_arrow rfl rfl

/-- Three edges of the nerve of a category form a triangle if the third is the composite. -/
theorem nonempty_compStruct {x y z : (nerve D) _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (h : nerve.homEquiv e ≫ nerve.homEquiv f = nerve.homEquiv g) :
    Nonempty (Edge.CompStruct e f g) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨e, rfl⟩ := nerve.edgeMk_surjective e
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
  rw [nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk, nerve.homEquiv_edgeMk] at h
  exact (nerve.nonempty_compStruct_iff _ _ _).2 h

end

section

variable {J D : Type u} [Category.{v} J] [Category.{v} D] {G : J ⥤ D} (c : Cocone G)

/-- The edge of the nerve that the leg of a cocone at a vertex is. -/
def legEdge (x : (nerve J) _⦋0⦌) : Edge ((nerveMap G).app _ x) (nerveEquiv.symm c.pt) :=
  nerve.homEquiv.symm (c.ι.app (nerveEquiv x))

/-- The arrow of the edge of a leg is the leg. -/
theorem homEquiv_legEdge (x : (nerve J) _⦋0⦌) :
    nerve.homEquiv (legEdge c x) = c.ι.app (nerveEquiv x) :=
  nerve.homEquiv.apply_symm_apply _

/-- The triangle of the nerve that the leg of a cocone at an edge is. -/
noncomputable def legTriangle {x y : (nerve J) _⦋0⦌} (e : Edge x y) :
    Edge.CompStruct (e.map (nerveMap G)) (legEdge c y) (legEdge c x) :=
  (nonempty_compStruct (by
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨e, rfl⟩ := nerve.edgeMk_surjective e
    exact (congrArg₂ (· ≫ ·) (nerve.homEquiv_edgeMk_map_nerveMap e G)
      (homEquiv_legEdge c _)).trans
        ((c.w e).trans (homEquiv_legEdge c (nerveEquiv.symm x)).symm))).some

variable {B : Type w₁} [Bicategory.{w₂, w₃} B] (X : Diagram (nerve D) B)

/-- The cocone of the values of a diagram at a cocone. -/
noncomputable def valueCocone : (⟨X.comap (nerveMap G)⟩ : Diagrams (nerve J) B) ⟶
    Diagrams.const (nerve J) (X.obj (nerveEquiv.symm c.pt)) :=
  Diagrams.ofCells (fun x => X.map (legEdge c x)) (fun e => X.comp (legTriangle c e))
    fun t => comp_assoc_of_areFaces X (areFaces_nerve (legTriangle c _) (legTriangle c _)
      (legTriangle c _) (t.map (nerveMap G)))

end

/-- A 2-cell of the kind of a right unitor is one. -/
theorem trans_symm_heq {B : Type w₁} [Bicategory.{w₂, w₃} B] {x y z : B} {f : x ⟶ y} {g : y ⟶ z}
    {h : x ⟶ z} (α : f ≫ g ≅ h) {i : z ⟶ z} (hi : i = 𝟙 z) {β : h ≫ i ≅ h}
    (hβ : β.hom = eqToHom (by rw [hi]) ≫ (ρ_ h).hom) :
    α ≪≫ β.symm ≍ α ≪≫ (ρ_ h).symm := by
  subst hi
  obtain rfl : β = ρ_ h := Iso.ext (hβ.trans (Category.id_comp _))
  rfl

section

open MonoidalCategory CartesianMonoidalCategory

variable {J D : Type (w + 1)} [Category.{0} J] [Category.{0} D] {G : J ⥤ D} (c : Cocone G)
  {B : Type (w + 1)} [Bicategory.{w, w} B]

/-- The edges of the map of a cocone at the vertices are the legs. -/
theorem edge_nerveCocone (x : (nerve J) _⦋0⦌) :
    ((prodEdge (.id x) edge₁).map (nerveCocone c)).edge = (legEdge c x).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  have h {a b : D} (f : a ⟶ b) : f ≫ 𝟙 b = eqToHom rfl ≫ f ≫ eqToHom rfl := by simp
  exact h (c.ι.app (nerveEquiv x))

/-- The components of the map of a cocone are the legs. -/
theorem component_nerveCocone (x : (nerve J) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ nerveCocone c) = (legEdge c x).edge := by
  have h : ((nerve J).σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{w + 1}))) =
      (prodEdge (.id x) edge₁).edge := Prod.ext rfl (by
    ext i
    fin_cases i <;> rfl)
  exact (component_eq_app_σ (nerveCocone c) x).trans
    ((congrArg ((nerveCocone c).app _) h).trans (edge_nerveCocone c x))

/-- The vertices of the map of a diagram are its objects. -/
theorem homEquiv_app_vertex {K : SSet.{w + 1}} (X : Diagram K B) (x : K _⦋0⦌) :
    (Diagram.homEquiv X).app _ x = cellVertex (X.obj x) :=
  vertex_ext (congrArg X.obj (yonedaEquiv_symm_vertex x))

/-- The composite of the maps of a cocone and of a diagram is read as the cocone of the values. -/
theorem isReadAs_valueCocone (X : Diagram (nerve D) B) :
    IsReadAs (nerveCocone c ≫ Diagram.homEquiv X) (valueCocone c X) := by
  have hZ : Diagram.homEquiv.symm (nerveCocone c ≫ Diagram.homEquiv X) =
      X.comap (nerveCocone c) := by
    rw [homEquiv_symm_comp, Equiv.symm_apply_apply]
  have h := cellEdge_map.{w + 1, w + 1, w + 1} (curry (X.comap (nerveCocone c)))
  have h₀ : (curry (X.comap (nerveCocone c))).obj (stdSimplex.obj₀Equiv.symm 0) =
      ⟨X.comap (nerveMap G)⟩ := by
    refine cellVertex_injective ((δ_one_cellEdge _).symm.trans
      ((congrArg ((duskinNerve (Diagrams (nerve J) B)).δ 1) h).trans ?_))
    rw [← hZ, δ_one_curry, ι₀_nerveCocone_assoc, homEquiv_symm_comp, Equiv.symm_apply_apply]
  have h₁ : (curry (X.comap (nerveCocone c))).obj (stdSimplex.obj₀Equiv.symm 1) =
      Diagrams.const _ (X.obj (nerveEquiv.symm c.pt)) := by
    refine cellVertex_injective ((δ_zero_cellEdge _).symm.trans
      ((congrArg ((duskinNerve (Diagrams (nerve J) B)).δ 0) h).trans ?_))
    have hc : ι₁ ≫ nerveCocone c ≫ Diagram.homEquiv X =
        SSet.const (cellVertex (X.obj (nerveEquiv.symm c.pt))) := by
      exact (ι₁_nerveCocone_assoc c _).trans
        ((const_comp _ _).trans (congrArg SSet.const (homEquiv_app_vertex X _)))
    rw [← hZ, δ_zero_curry hc]
  rw [IsReadAs, homEquiv_symm_comp, Equiv.symm_apply_apply,
    ← cellEdge_map.{w + 1, w + 1, w + 1} (curry (X.comap (nerveCocone c)))]
  refine cellEdge_congr h₀ h₁ (Diagrams.trans_heq h₀ h₁ (fun x => X.map_heq (edge_nerveCocone c x))
    fun {x y} e => ?_)
  refine (naturality_heq X (s' := legTriangle c e) (t' := .compId (legEdge c x))
    (nerve_ext_two ?_ ?_) (nerve_ext_two ?_ ?_)).trans
      (trans_symm_heq _ (X.map_id _) (X.comp_compId _))
  · refine (Edge.CompStruct.d₂ _).trans (Eq.trans ?_ (legTriangle c e).d₂.symm)
    exact congrArg (fun φ => φ.app _ e.edge) (ι₀_nerveCocone c)
  · exact (Edge.CompStruct.d₀ _).trans ((edge_nerveCocone c y).trans (legTriangle c e).d₀.symm)
  · exact (Edge.CompStruct.d₂ _).trans ((edge_nerveCocone c x).trans (Edge.CompStruct.d₂ _).symm)
  · refine (Edge.CompStruct.d₀ _).trans (Eq.trans ?_ (Edge.CompStruct.d₀ _).symm)
    exact congrArg (fun φ => φ.app _ e.edge) (ι₁_nerveCocone c)

end

end ComparisonTheorems.TCPresentation
