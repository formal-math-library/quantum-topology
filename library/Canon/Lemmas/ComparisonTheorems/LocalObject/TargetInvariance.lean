import Canon.Export.Higher.MappingSpacePostcomp
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.SimplicialPresheaf.MappingSpaceInvariance

/-!
# Mapping spaces of diagrams under maps of the target

Composition with a map of diagrams of simplicial sets acts on mapping spaces; it depends on the
path component of the map up to homotopy. A levelwise weak homotopy equivalence between injectively
fibrant diagrams has an inverse up to homotopy, since restriction along it is a weak equivalence of
mapping spaces into injectively fibrant diagrams, and so composition with it is a weak equivalence
of the mapping spaces out of every diagram.

## Main results

* `ComparisonTheorems.LocalObject.precomp_postcomp`: composition in the target is natural in the source.
* `ComparisonTheorems.LocalObject.weakEquivalences_postcomp`: invariance of mapping spaces in the target.
* `ComparisonTheorems.LocalObject.exists_comparison`: two injectively fibrant replacements of a diagram
  receive naturally equivalent mapping spaces.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
open SimplicialPresheaf

noncomputable section

namespace ComparisonTheorems.LocalObject

/-! ### Edges -/

section Edge

variable {K : SSet.{u}} {x y : K _⦋0⦌}

/-- The map `Δ[1] ⟶ K` of an edge takes the initial vertex to the source of the edge. -/
theorem app_obj₀Equiv_zero (e : SSet.Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = x := by
  have h : SSet.stdSimplex.obj₀Equiv.{u}.symm 0 =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (1 : Fin 2)) := by
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl
  rw [h, SSet.yonedaEquiv_symm_app_objEquiv_symm]
  exact e.src_eq

/-- The map `Δ[1] ⟶ K` of an edge takes the final vertex to the target of the edge. -/
theorem app_obj₀Equiv_one (e : SSet.Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = y := by
  have h : SSet.stdSimplex.obj₀Equiv.{u}.symm 1 =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2)) := by
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl
  rw [h, SSet.yonedaEquiv_symm_app_objEquiv_symm]
  exact e.tgt_eq

end Edge

variable {J : Type u} [SmallCategory J] {W W' Y Y' Y'' : J ⥤ SSet.{u}}

/-! ### Composition in the target -/

/-- Composition with a composite is the composite of the compositions. -/
theorem postcomp_comp (W : J ⥤ SSet.{u}) (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    Export.mappingSpacePostcomp W (g ≫ h) =
      Export.mappingSpacePostcomp W g ≫ Export.mappingSpacePostcomp W h := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J
  exact eHomWhiskerLeft_comp SSet.{u} W g h

/-- Composition with an identity is the identity. -/
theorem postcomp_id (W Y : J ⥤ SSet.{u}) :
    Export.mappingSpacePostcomp W (𝟙 Y) = 𝟙 (mappingSpace W Y) := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J
  exact eHomWhiskerLeft_id SSet.{u} W Y

/-- Composition in the target is natural in the source. -/
theorem precomp_postcomp (s : W ⟶ W') (g : Y ⟶ Y') :
    mappingSpacePrecomp s Y ≫ Export.mappingSpacePostcomp W g =
      Export.mappingSpacePostcomp W' g ≫ mappingSpacePrecomp s Y' := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J
  exact (eHom_whisker_exchange SSet.{u} s g).symm

/-! ### Vertices of mapping spaces -/

/-- Maps of diagrams are the vertices of the mapping space. -/
def vertex : (Y ⟶ Y') ≃ (mappingSpace Y Y') _⦋0⦌ :=
  (Enriched.FunctorCategory.homEquiv SSet.{u}).trans (SSet.unitHomEquiv _)

/-- Restriction along `s` takes the vertex of `g` to the vertex of `s ≫ g`. -/
theorem precomp_vertex (s : W ⟶ W') (g : W' ⟶ Y) :
    (mappingSpacePrecomp s Y).app _ (vertex g) = vertex (s ≫ g) := by
  have h : Enriched.FunctorCategory.homEquiv SSet.{u} g ≫ mappingSpacePrecomp s Y =
      Enriched.FunctorCategory.homEquiv SSet.{u} (s ≫ g) := by
    rw [Enriched.FunctorCategory.homEquiv_comp, mappingSpacePrecomp, tensorHom_def',
      leftUnitor_inv_naturality_assoc]
    simp only [Category.assoc]
  exact congrArg (SSet.unitHomEquiv _) h

/-- Composition with `g` takes the vertex of `f` to the vertex of `f ≫ g`. -/
theorem postcomp_vertex (f : W ⟶ Y) (g : Y ⟶ Y') :
    (Export.mappingSpacePostcomp W g).app _ (vertex f) = vertex (f ≫ g) := by
  have h : Enriched.FunctorCategory.homEquiv SSet.{u} f ≫ Export.mappingSpacePostcomp W g =
      Enriched.FunctorCategory.homEquiv SSet.{u} (f ≫ g) := by
    change _ ≫ (ρ_ (mappingSpace W Y)).inv ≫
      mappingSpace W Y ◁ Enriched.FunctorCategory.homEquiv SSet.{u} g ≫
        Enriched.FunctorCategory.enrichedComp SSet.{u} W Y Y' = _
    rw [Enriched.FunctorCategory.homEquiv_comp,
      tensorHom_def, rightUnitor_inv_naturality_assoc, ← unitors_inv_equal]
    simp only [Category.assoc]
  exact congrArg (SSet.unitHomEquiv _) h

/-- Composition with a vertex of the mapping space `Map(Y, Y')`. -/
def act (W : J ⥤ SSet.{u}) (x : (mappingSpace Y Y') _⦋0⦌) :
    mappingSpace W Y ⟶ mappingSpace W Y' :=
  lift (𝟙 _) (SSet.const x) ≫ Enriched.FunctorCategory.enrichedComp SSet.{u} W Y Y'

/-- The vertex of a map acts by composition with the map. -/
theorem act_vertex (W : J ⥤ SSet.{u}) (g : Y ⟶ Y') :
    act W (vertex g) = Export.mappingSpacePostcomp W g := by
  have h : SSet.const (vertex g) =
      toUnit (mappingSpace W Y) ≫ Enriched.FunctorCategory.homEquiv SSet.{u} g := by
    rw [← (SSet.unitHomEquiv _).symm_apply_apply (Enriched.FunctorCategory.homEquiv SSet.{u} g)]
    exact (SSet.comp_const _ _).symm
  change _ = (ρ_ (mappingSpace W Y)).inv ≫
      mappingSpace W Y ◁ Enriched.FunctorCategory.homEquiv SSet.{u} g ≫
        Enriched.FunctorCategory.enrichedComp SSet.{u} W Y Y'
  rw [act, h, ← Category.assoc]
  congr 1

/-- The ends of an edge of `Map(Y, Y')` act by homotopic maps. -/
def homotopyAct (W : J ⥤ SSet.{u}) {x y : (mappingSpace Y Y') _⦋0⦌} (e : SSet.Edge x y) :
    SSet.Homotopy (act W x) (act W y) where
  h := mappingSpace W Y ◁ SSet.yonedaEquiv.symm e.edge ≫
    Enriched.FunctorCategory.enrichedComp SSet.{u} W Y Y'
  h₀ := by
    rw [← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [Category.assoc, whiskerLeft_snd, SSet.ι₀_snd_assoc, SSet.const_comp, app_obj₀Equiv_zero]
    rfl
  h₁ := by
    rw [← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [Category.assoc, whiskerLeft_snd, SSet.ι₁_snd_assoc, SSet.const_comp, app_obj₀Equiv_one]
    rfl
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    exact hx.elim

/-- Maps in one path component of the mapping space act by composition in one homotopy class. -/
theorem mk_postcomp_eq (W : J ⥤ SSet.{u}) {g g' : Y ⟶ Y'}
    (h : SSet.π₀.mk (vertex g) = SSet.π₀.mk (vertex g')) :
    HomotopyClass.mk (Export.mappingSpacePostcomp W g) =
      HomotopyClass.mk (Export.mappingSpacePostcomp W g') := by
  rw [← act_vertex, ← act_vertex]
  exact congrArg (SSet.π₀.lift (fun x ↦ HomotopyClass.mk (act W x)) fun _ _ e ↦
    HomotopyClass.mk_eq_of_homotopy (homotopyAct W e)) h

/-- A map with an inverse up to paths in the mapping spaces induces, by composition, a weak homotopy
equivalence of the mapping spaces out of every diagram. -/
theorem weakEquivalences_postcomp_of_inverse (W : J ⥤ SSet.{u}) {g : Y ⟶ Y'} {h : Y' ⟶ Y}
    (hgh : SSet.π₀.mk (vertex (g ≫ h)) = SSet.π₀.mk (vertex (𝟙 Y)))
    (hhg : SSet.π₀.mk (vertex (h ≫ g)) = SSet.π₀.mk (vertex (𝟙 Y'))) :
    SSet.weakEquivalences (Export.mappingSpacePostcomp W g) := by
  refine (weakEquivalences_iff_isWeakEquivalence _).2 fun K _ ↦
    HomotopyClass.precomp_bijective_of_homotopyInverse _ (Export.mappingSpacePostcomp W h) ?_ ?_ K
  · rw [← postcomp_comp, ← postcomp_id]
    exact mk_postcomp_eq W hgh
  · rw [← postcomp_comp, ← postcomp_id]
    exact mk_postcomp_eq W hhg

/-! ### Invariance in the target -/

variable {Z R R' : J ⥤ SSet.{u}}

/-- Composition on both sides respects path components of mapping spaces. -/
theorem mk_vertex_comp_congr (f : W ⟶ Y) {a b : Y ⟶ Y'} (g : Y' ⟶ Y'')
    (h : SSet.π₀.mk (vertex a) = SSet.π₀.mk (vertex b)) :
    SSet.π₀.mk (vertex (f ≫ a ≫ g)) = SSet.π₀.mk (vertex (f ≫ b ≫ g)) := by
  have h' := congrArg (SSet.mapπ₀ (mappingSpacePrecomp f Y''))
    (congrArg (SSet.mapπ₀ (Export.mappingSpacePostcomp Y g)) h)
  simpa only [SSet.mapπ₀_mk, postcomp_vertex, precomp_vertex] using h'

/-- A map to an injectively fibrant diagram extends along a levelwise weak homotopy equivalence, up
to a path in the mapping space. -/
theorem exists_extension_up_to_path {r : Z ⟶ R} (hr : injectiveWeakEquivalences J r)
    (hR' : injectiveFibrations J (terminal.from R')) (r' : Z ⟶ R') :
    ∃ h : R ⟶ R', SSet.π₀.mk (vertex (r ≫ h)) = SSet.π₀.mk (vertex r') := by
  obtain ⟨c, hc⟩ := (isWeakEquivalence_mappingSpacePrecomp_of_app
    (fun j ↦ (weakEquivalences_iff_isWeakEquivalence _).1 (hr j)) hR').bijective_mapπ₀.2
      (SSet.π₀.mk (vertex r'))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨h, rfl⟩ := vertex.surjective x
  exact ⟨h, by rwa [SSet.mapπ₀_mk, precomp_vertex] at hc⟩

/-- Two maps to an injectively fibrant diagram lie in one path component once their restrictions
along a levelwise weak homotopy equivalence do. -/
theorem mk_vertex_eq_of_comp {r : Z ⟶ R} (hr : injectiveWeakEquivalences J r)
    (hR' : injectiveFibrations J (terminal.from R')) {a b : R ⟶ R'}
    (h : SSet.π₀.mk (vertex (r ≫ a)) = SSet.π₀.mk (vertex (r ≫ b))) :
    SSet.π₀.mk (vertex a) = SSet.π₀.mk (vertex b) :=
  (isWeakEquivalence_mappingSpacePrecomp_of_app
    (fun j ↦ (weakEquivalences_iff_isWeakEquivalence _).1 (hr j)) hR').bijective_mapπ₀.1 (by
      rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, precomp_vertex, precomp_vertex])

/-- **Fibrant replacements are unique up to natural weak equivalence.** For two levelwise weak
homotopy equivalences `r : Z ⟶ R` and `r' : Z ⟶ R'` to injectively fibrant diagrams there is a map
`h : R ⟶ R'`, under `Z` up to a path in the mapping space, such that composition with `h` is a weak
homotopy equivalence of the mapping spaces out of every diagram. -/
theorem exists_comparison {r : Z ⟶ R} {r' : Z ⟶ R'} (hr : injectiveWeakEquivalences J r)
    (hr' : injectiveWeakEquivalences J r') (hR : injectiveFibrations J (terminal.from R))
    (hR' : injectiveFibrations J (terminal.from R')) :
    ∃ h : R ⟶ R', SSet.π₀.mk (vertex (r ≫ h)) = SSet.π₀.mk (vertex r') ∧
      ∀ W : J ⥤ SSet.{u}, SSet.weakEquivalences (Export.mappingSpacePostcomp W h) := by
  obtain ⟨h, hh⟩ := exists_extension_up_to_path hr hR' r'
  obtain ⟨k, hk⟩ := exists_extension_up_to_path hr' hR r
  refine ⟨h, hh, fun W ↦ weakEquivalences_postcomp_of_inverse W (h := k)
    (mk_vertex_eq_of_comp hr hR ?_) (mk_vertex_eq_of_comp hr' hR' ?_)⟩
  · have := mk_vertex_comp_congr (𝟙 Z) k hh
    rw [Category.id_comp, Category.id_comp, Category.assoc, hk] at this
    rwa [Category.comp_id]
  · have := mk_vertex_comp_congr (𝟙 Z) h hk
    rw [Category.id_comp, Category.id_comp, Category.assoc, hh] at this
    rwa [Category.comp_id]

/-- **Invariance of mapping spaces in the target.** Composition with a levelwise weak homotopy
equivalence between injectively fibrant diagrams is a weak homotopy equivalence of the mapping
spaces out of every diagram. -/
theorem weakEquivalences_postcomp (W : J ⥤ SSet.{u}) {g : Y ⟶ Y'}
    (hg : injectiveWeakEquivalences J g) (hY : injectiveFibrations J (terminal.from Y))
    (hY' : injectiveFibrations J (terminal.from Y')) :
    SSet.weakEquivalences (Export.mappingSpacePostcomp W g) := by
  obtain ⟨h, hgh⟩ := exists_extension_up_to_path hg hY (𝟙 Y)
  refine weakEquivalences_postcomp_of_inverse W hgh (mk_vertex_eq_of_comp hg hY' ?_)
  have := mk_vertex_comp_congr (𝟙 Y) g hgh
  rw [Category.id_comp, Category.id_comp, Category.assoc, Category.id_comp] at this
  rwa [Category.comp_id]

/-- If composition with `g` is a weak equivalence of the mapping spaces out of every diagram, then
restriction along a map is a weak equivalence of mapping spaces into the source of `g` exactly when
it is one into the target of `g`. -/
theorem weakEquivalences_precomp_iff {g : Y ⟶ Y'}
    (hg : ∀ W : J ⥤ SSet.{u}, SSet.weakEquivalences (Export.mappingSpacePostcomp W g))
    (s : W ⟶ W') : SSet.weakEquivalences (mappingSpacePrecomp s Y) ↔
      SSet.weakEquivalences (mappingSpacePrecomp s Y') := by
  simp only [weakEquivalences_iff_isWeakEquivalence] at hg ⊢
  refine ⟨fun h ↦ (hg W').of_comp_left ?_, fun h ↦ (hg W).of_comp_right ?_⟩
  · rw [← precomp_postcomp]
    exact h.comp (hg W)
  · rw [precomp_postcomp]
    exact (hg W').comp h

end ComparisonTheorems.LocalObject
