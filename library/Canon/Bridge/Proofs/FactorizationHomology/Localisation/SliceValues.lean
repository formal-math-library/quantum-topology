/-
The values of coherent functors on the tautological cocone of the part over an object.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceInduction
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceReading
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.Colimit

/-!
# Values on the tautological cocone

Coherent functors on a topological category, composed with the tautological cocone of the part
over `M` of a full simplicial subset, give data on the cylinder.

* `sliceData`, `tri_sliceData`: these data and their triangles over prisms.
* `LinearData.ExtendsCocone`: out of two objects with the property the triangles of coherent
  functors are those of a cocone; the chosen values have this property.
* `sliceReading`: coherent functors that extend the functor on disks read as it at the lower end.
* `cocone_sliceData_leg`, `cocone_sliceData_cell`: if they extend a cocone at `M`, the legs and the
  isomorphisms of their cocone are those of that cocone.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open OperadicNerve PrTensor PrTensor.PrOp.Fam DiskFunctor LinearStructure

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))
  (Q : Set ((OperadicNerve U hC) _⦋0⦌))
  (m : (underlying (proj U hC) : SSet.{w + 2}) _⦋0⦌) {k : Type w} [CommRing k]

/-- The data of coherent functors on the tautological cocone over `m`. -/
abbrev sliceData (Λ : LinearData k C hC) : CellMap k (fullOver Q m ⊗ Δ[1]) :=
  CellMap.ofHom (subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m ≫ Λ.toPrOp U)

variable {Q} {m}

/-- The triangle of the data over a prism whose triangle is that of morphisms and a path. -/
theorem tri_sliceData (Λ : LinearData k C hC) {u v x : (fullOver Q m ⊗ Δ[1]) _⦋0⦌}
    {e₀₁ : SSet.Edge u v} {e₁₂ : SSet.Edge v x} {e₀₂ : SSet.Edge u x}
    (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) {l : ℕ} (f : Fin 3 × Fin 2 →o Fin (l + 1))
    (τ : (underlying (proj U hC) : SSet.{w + 2}) _⦋l⦌) {htop : _} {hbot : _} (ε : ⦋2⦌ ⟶ ⦋1⦌)
    (ht : t.simplex = (prismSimplex m f τ htop hbot, SSet.stdSimplex.objEquiv.symm ε))
    {N₀ N₁ N₂ : C} {a : N₀ ⟶ N₁} {b : N₁ ⟶ N₂} {c : N₀ ⟶ N₂} {α : Path c (a ≫ b)}
    (hτ : (underlying (proj U hC) : SSet.{w + 2}).map (cylShape f ε).op τ =
      underTriangle hinj a b α) :
    (sliceData Q m Λ).tri t = ⟨single (Λ.value N₀), single (Λ.value N₁), single (Λ.value N₂),
      Hom.ofFunctor (Λ.fn a) (Λ.good a), Hom.ofFunctor (Λ.fn b) (Λ.good b),
      Hom.ofFunctor (Λ.fn c) (Λ.good c),
      compCell (Λ.good c) (Λ.good a) (Λ.good b)
        (Λ.triangleIso (Path.Homotopic.Quotient.mk α))⟩ := by
  refine (tri_ofHom _ t).trans ?_
  have e : (subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m).app (op ⦋2⦌) t.simplex =
      underTriangle hinj a b α := by
    rw [ht]
    exact (cocone_app_prismSimplex f τ ε).trans hτ
  refine Eq.trans ?_ (Λ.tri_simplexData_underTriangle hinj a b α)
  rw [← e]
  exact congrArg (fun D : OrderData k (ULift.{w + 1} (Fin 3)) =>
    D.tri (i := ⟨0⟩) (j := ⟨1⟩) (l := ⟨2⟩) (by decide : (0 : Fin 3) ≤ 1)
      (by decide : (1 : Fin 3) ≤ 2)) (OrderData.ofFunctor_toFunctor (k := k) _)

/-- A unit followed by an isomorphism is that isomorphism. -/
theorem inv_unit_comp_heq {X Y : PrOp.Fam.{w} k} {e f g : X ⟶ Y} {he : e = f} {u : e ⟶ f}
    (hu : u = eqToHom he) (v : e ⟶ g) : Groupoid.inv u ≫ v ≍ v := by
  subst hu
  rw [CellMap.inv_eqToHom]
  exact eqToHom_comp_heq v _

/-- The cell of the cocone of data on a cylinder whose upper triangle is a unit. -/
theorem cocone_cell_heq_downIso {K : SSet.{w + 2}} (H : CellMap k (K ⊗ Δ[1])) (hH : H.IsUnary)
    {E : PrOp.Fam.{w} k} (h₁ : H.comap (endAt K 1) = CellMap.constData K E) {a b : K _⦋0⦌}
    (e : SSet.Edge a b)
    (hu : (H.tri (cylTri (SSet.Edge.CompStruct.idComp e) (show (0 : Fin 2) ≤ 1 by decide)
      (show (1 : Fin 2) ≤ 1 by decide))).IsUnit) :
    (H.cocone hH h₁).cell e ≍ (H.tri (cylTri (SSet.Edge.CompStruct.compId e)
      (show (0 : Fin 2) ≤ 0 by decide) (show (0 : Fin 2) ≤ 1 by decide))).cell := by
  obtain ⟨he, hu⟩ := hu
  exact (Transf.nat_cast _ _ e).trans (inv_unit_comp_heq (he := he) hu (H.downIso e))

variable {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P} {L : F.LinearStructure k}
  {Large : C → Prop}

/-- The triangle of coherent functors at morphisms and a class of paths. -/
abbrev LinearData.classTri (Λ : LinearData k C hC) {N₀ N₁ N₂ : C} {a : N₀ ⟶ N₁} {b : N₁ ⟶ N₂}
    {c : N₀ ⟶ N₂} (α : Path.Homotopic.Quotient c (a ≫ b)) : Tri k :=
  ⟨single (Λ.value N₀), single (Λ.value N₁), single (Λ.value N₂),
    Hom.ofFunctor (Λ.fn a) (Λ.good a), Hom.ofFunctor (Λ.fn b) (Λ.good b),
    Hom.ofFunctor (Λ.fn c) (Λ.good c),
    compCell (Λ.good c) (Λ.good a) (Λ.good b) (Λ.triangleIso α)⟩

/-- Out of two objects with the property the triangles of coherent functors are those of a
cocone. -/
def LinearData.ExtendsCocone (Λ : LinearData k C hC) {N : C} (p : L.Pick Large N) : Prop :=
  ∀ {D D' : {D : C // P D}} {a : D.1 ⟶ D'.1} {b : D'.1 ⟶ N} {c : D.1 ⟶ N}
    (α : Path.Homotopic.Quotient c (a ≫ b)), Λ.classTri α = sideTriangle p α

/-- The coherent functors of chosen values extend the chosen cocones. -/
theorem extendsCocone_linearData (hL : ∀ {M N : C}, (M ⟶ N) → Large M → Large N)
    (pick : ∀ M, L.Pick Large M) (hP : ∀ D : {D : C // P D}, ¬ Large D.1)
    (hpick : ∀ D : {D : C // P D}, pick D.1 = Pick.taut D (hP D)) (hF : F.IsStrictId) (N : C) :
    (linearData hL pick).ExtendsCocone (pick N) :=
  fun {D D' _ _ _} α => tri_linearData_out hL pick (hP D) (hP D') hF (hpick D) (hpick D') α

variable (Λ : LinearData k C hC) (hP : ∀ D : {D : C // P D}, ¬ Large D.1)
  (hlow : ∀ D : {D : C // P D}, Λ.ExtendsCocone (Pick.taut (L := L) (Large := Large) D (hP D)))
  (hQ : ∀ N, pt U hC N ∈ Q ↔ P N) {M : C} (hm : m.1 = pt U hC M)

include hinj in
/-- Over two objects with the property the triangle is that of the cocone extended. -/
theorem tri_sliceData_out {u v x : (fullOver Q m ⊗ Δ[1]) _⦋0⦌} {e₀₁ : SSet.Edge u v}
    {e₁₂ : SSet.Edge v x} {e₀₂ : SSet.Edge u x} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) {l : ℕ}
    (f : Fin 3 × Fin 2 →o Fin (l + 1)) (τ : (underlying (proj U hC) : SSet.{w + 2}) _⦋l⦌)
    {htop : _} {hbot : _} (ε : ⦋2⦌ ⟶ ⦋1⦌)
    (ht : t.simplex = (prismSimplex m f τ htop hbot, SSet.stdSimplex.objEquiv.symm ε))
    {D D' : {D : C // P D}} {N : C} {p : L.Pick Large N} (hp : Λ.ExtendsCocone p)
    {a : D.1 ⟶ D'.1} {b : D'.1 ⟶ N} {c : D.1 ⟶ N} {α : Path c (a ≫ b)}
    (hτ : (underlying (proj U hC) : SSet.{w + 2}).map (cylShape f ε).op τ =
      underTriangle hinj a b α) :
    (sliceData Q m Λ).tri t = sideTriangle p (Path.Homotopic.Quotient.mk α) :=
  (tri_sliceData hinj Λ t f τ ε ht hτ).trans (hp _)

/-- The vertex of a morphism from an object with the property. -/
abbrev readingVertex (D : {D : C // P D}) (f : D.1 ⟶ M) : fullOver Q m _⦋0⦌ :=
  fullVertex hinj hm f ((hQ D.1).2 D.2)

/-- The edge of a morphism over `M` up to a path. -/
abbrev readingEdge {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
    (γ : Path f (a ≫ f')) :
    SSet.Edge (readingVertex hinj hQ hm D f) (readingVertex hinj hQ hm D' f') :=
  lowerEdge hinj hm a f' γ ((hQ D.1).2 D.2) ((hQ D'.1).2 D'.2)

include hlow in
/-- Compatible paths give a triangle of edges that reads as that of the functor on disks. -/
theorem exists_compStruct_readingEdge {D D' D'' : {D : C // P D}} (a : D.1 ⟶ D'.1)
    (b : D'.1 ⟶ D''.1) (c : D.1 ⟶ D''.1) (f'' : D''.1 ⟶ M) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M)
    (α : Path c (a ≫ b)) (β : Path f' (b ≫ f'')) (γ : Path f (a ≫ f')) (δ : Path f (c ≫ f''))
    (hh : (γ.trans (β.map (f := fun q => a ≫ q)
        ((hC D.1 D'.1 M).comp (continuous_const.prodMk continuous_id)))).Homotopic
      ((δ.trans (α.map (f := fun q => q ≫ f'')
        ((hC D.1 D''.1 M).comp (continuous_id.prodMk continuous_const)))).cast rfl
          (Category.assoc a b f'').symm)) :
    ∃ t : SSet.Edge.CompStruct (readingEdge hinj hQ hm a f' γ) (readingEdge hinj hQ hm b f'' β)
        (readingEdge hinj hQ hm c f'' δ),
      ((sliceData Q m Λ).comap (endAt _ 0)).tri t =
        sideTriangle (Pick.taut (L := L) (Large := Large) D'' (hP D''))
          (Path.Homotopic.Quotient.mk α) := by
  obtain ⟨t, s, htop, hbot, h₃, ht⟩ := exists_compStruct_lowerEdge hinj hm a f' γ
    ((hQ D.1).2 D.2) ((hQ D'.1).2 D'.2) ((hQ D''.1).2 D''.2) b f'' α β δ hh
  have hτ : (underlying (proj U hC) : SSet.{w + 2}).map
      (cylShape coneShape (SimplexCategory.const ⦋2⦌ ⦋1⦌ 0)).op s = underTriangle hinj a b α :=
    (map_op_congr _ (show cylShape coneShape (SimplexCategory.const ⦋2⦌ ⦋1⦌ 0) =
      SimplexCategory.δ 3 from SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => by fin_cases i <;> rfl)))).trans h₃
  have ht' : (t.map (endAt (fullOver Q m) 0)).simplex = (prismSimplex m coneShape s htop hbot,
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋1⦌ 0)) :=
    Prod.ext ht (SSet.stdSimplex.ext _ _ fun i => rfl)
  refine ⟨t, ?_⟩
  exact (CellMap.tri_comap _ _ t).trans (tri_sliceData_out (N := D''.1) hinj Λ
    (t.map (endAt (fullOver Q m) 0)) coneShape s (htop := htop) (hbot := hbot)
    (SimplexCategory.const ⦋2⦌ ⦋1⦌ 0) ht' (hlow D'') hτ)

theorem bijective_readingVertex : Function.Bijective
    fun p : Σ D : {D : C // P D}, (D.1 ⟶ M) => readingVertex hinj hQ hm p.1 p.2 := by
  refine ⟨fun ⟨⟨D, hD⟩, f⟩ ⟨⟨D', hD'⟩, f'⟩ h => ?_, fun v => ?_⟩
  · have e := congrArg (fun v => (subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m).app _
      ((((fullOver Q m).σ 0 v), SSet.yonedaEquiv (𝟙 Δ[1])) : (fullOver Q m ⊗ Δ[1]) _⦋1⦌)) h
    have e' : (ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ f') :=
      (subcomplexOverCocone_app_overVertex hinj _ m hm f _).symm.trans
        (e.trans (subcomplexOverCocone_app_overVertex hinj _ m hm f' _))
    obtain rfl : D = D' := underPoint_injective hinj ((map_zero_mk₁ hinj f).symm.trans
      ((congrArg _ e').trans (map_zero_mk₁ hinj f')))
    obtain rfl : f = f' := ofNerveUnderlying_mk₁_injective hinj e'
    rfl
  · obtain ⟨N, g, hN, rfl⟩ := exists_eq_overVertex hinj _ m hm v
    have hN' : pt U hC N ∈ Q := by
      have := hN (𝟙 _)
      rwa [op_id, CategoryTheory.Functor.map_id] at this
    exact ⟨⟨⟨N, (hQ N).1 hN'⟩, g⟩, rfl⟩

/-- Two constant corners. -/
theorem homotopic_corner' {D D' : C} (a : D ⟶ D') (f' : D' ⟶ M) {f : D ⟶ M}
    (γ : Path f (a ≫ f')) :
    (γ.trans (((Path.refl f').cast (y' := 𝟙 D' ≫ f') rfl (Category.id_comp f')).map
        (f := fun q => a ≫ q) ((hC D D' M).comp (continuous_const.prodMk continuous_id)))).Homotopic
      ((γ.trans (((Path.refl a).cast (y' := a ≫ 𝟙 D') rfl (Category.comp_id a)).map
        (f := fun q => q ≫ f') ((hC D D' M).comp (continuous_id.prodMk continuous_const)))).cast
          rfl (Category.assoc a (𝟙 D') f').symm) :=
  ((homotopic_trans_const γ _ fun _ => rfl).trans (homotopic_of_forall_eq fun _ => rfl)).trans
    ((homotopic_trans_const γ _ fun _ => rfl).symm.pathCast rfl
      (Category.assoc a (𝟙 D') f').symm)

include hlow in
theorem exists_compStruct_unit {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M)
    {f : D.1 ⟶ M} (γ : Path f (a ≫ f')) :
    ∃ (v : fullOver Q m _⦋0⦌) (e₁₂ : SSet.Edge (readingVertex hinj hQ hm D' f') v)
      (e₀₂ : SSet.Edge (readingVertex hinj hQ hm D f) v)
      (t : SSet.Edge.CompStruct (readingEdge hinj hQ hm a f' γ) e₁₂ e₀₂),
      ((sliceData Q m Λ).comap (endAt _ 0)).tri t =
        sideTriangle (Pick.taut (L := L) (Large := Large) D' (hP D'))
          (Path.Homotopic.Quotient.mk ((Path.refl a).cast rfl (Category.comp_id a))) := by
  obtain ⟨t, ht⟩ := exists_compStruct_readingEdge hinj Λ hP hlow hQ hm a (𝟙 D'.1) a f' f'
    f ((Path.refl a).cast rfl (Category.comp_id a))
    ((Path.refl f').cast rfl (Category.id_comp f')) γ γ (homotopic_corner' (hC := hC) a f' γ)
  exact ⟨_, _, _, t, ht⟩

/-- The reading of the lower end. -/
def sliceReading :
    SliceReading L Large hP M ((sliceData Q m Λ).comap (endAt _ 0)) where
  vertex := readingVertex hinj hQ hm
  vertex_bijective := bijective_readingVertex hinj hQ hm
  obj_vertex D f := by
    obtain ⟨_, _, _, t, ht⟩ := exists_compStruct_unit hinj Λ hP hlow hQ hm (𝟙 D.1) f
      ((Path.refl f).cast rfl (Category.id_comp f))
    exact congrArg Tri.pt₀ ht
  edge := readingEdge hinj hQ hm
  map_edge {D D'} a f' {f} γ := by
    obtain ⟨_, _, _, t, ht⟩ := exists_compStruct_unit hinj Λ hP hlow hQ hm a f' γ
    exact congr_arg_heq Tri.hom₀₁ ht
  triangle := exists_compStruct_readingEdge hinj Λ hP hlow hQ hm
  induction S hS hlow := slice_induction hinj hm hS fun {N N'} a f' {f} γ hN hN' =>
    hlow (D := ⟨N, (hQ N).1 hN⟩) (D' := ⟨N', (hQ N').1 hN'⟩) a f' γ

/-! ### The cocone -/

theorem map_readingEdge {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M)
    {f : D.1 ⟶ M} (γ : Path f (a ≫ f')) (g : ⦋2⦌ ⟶ ⦋1⦌) :
    (fullOver Q m).map g.op (readingEdge hinj hQ hm a f' γ).edge =
      prismSimplex m (lowerShape.comp (g.toOrderHom.prodMap OrderHom.id))
        (underTriangle hinj a f' γ) (ι₁_top_face (lower_top hinj hm a f' γ) g)
        (fun _ => lower_bot hinj a f' γ ((hQ D.1).2 D.2) ((hQ D'.1).2 D'.2) _) :=
  map_prismSimplex g lowerShape _ (htop := lower_top hinj hm a f' γ)
    (hbot := lower_bot hinj a f' γ ((hQ D.1).2 D.2) ((hQ D'.1).2 D'.2))

variable {p : L.Pick Large M} (hp : Λ.ExtendsCocone p)

include hp in
/-- The triangle with two lower vertices over an edge. -/
theorem tri_sliceData_down {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M)
    {f : D.1 ⟶ M} (γ : Path f (a ≫ f')) :
    (sliceData Q m Λ).tri
        (cylTri (SSet.Edge.CompStruct.compId (readingEdge hinj hQ hm a f' γ))
          (show (0 : Fin 2) ≤ 0 by decide) (show (0 : Fin 2) ≤ 1 by decide)) =
      sideTriangle p (Path.Homotopic.Quotient.mk γ) := by
  refine tri_sliceData_out hinj Λ _
    (lowerShape.comp ((SimplexCategory.σ (1 : Fin 2)).toOrderHom.prodMap OrderHom.id))
    (underTriangle hinj a f' γ)
    (htop := ι₁_top_face (lower_top hinj hm a f' γ) (SimplexCategory.σ 1))
    (hbot := fun i => lower_bot hinj a f' γ ((hQ D.1).2 D.2) ((hQ D'.1).2 D'.2) _)
    (SimplexCategory.mkOfLeComp (n := 1) 0 0 1 (by decide) (by decide)) ?_ hp ?_
  · exact Prod.ext (map_readingEdge hinj hQ hm a f' γ (SimplexCategory.σ 1)) rfl
  · refine (map_op_congr _ (?_ : _ = 𝟙 ⦋2⦌)).trans ?_
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
    · rw [op_id, CategoryTheory.Functor.map_id]
      rfl

/-- The triangle with two upper vertices over an edge is a unit. -/
theorem isUnit_sliceData_up {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M)
    {f : D.1 ⟶ M} (γ : Path f (a ≫ f')) :
    ((sliceData Q m Λ).tri
      (cylTri (SSet.Edge.CompStruct.idComp (readingEdge hinj hQ hm a f' γ))
        (show (0 : Fin 2) ≤ 1 by decide) (show (1 : Fin 2) ≤ 1 by decide))).IsUnit := by
  let α : Path f (f ≫ 𝟙 M) := (Path.refl f).cast rfl (Category.comp_id f)
  have hτ : (underlying (proj U hC) : SSet.{w + 2}).map
      (cylShape (lowerShape.comp ((SimplexCategory.σ (0 : Fin 2)).toOrderHom.prodMap OrderHom.id))
        (SimplexCategory.mkOfLeComp (n := 1) 0 1 1 (by decide) (by decide))).op
        (underTriangle hinj a f' γ) = underTriangle hinj f (𝟙 M) α := by
    rw [underTriangle_id_right hinj f α fun _ => (Category.comp_id f).symm,
      ← (edgeAt_underTriangle hinj a f' γ).2.2]
    change _ = (underlying (proj U hC) : SSet.{w + 2}).map _
      ((underlying (proj U hC) : SSet.{w + 2}).map _ _)
    rw [← Functor.map_comp_apply, ← op_comp]
    exact map_op_congr _
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))
  rw [tri_sliceData hinj Λ
      (cylTri (SSet.Edge.CompStruct.idComp (readingEdge hinj hQ hm a f' γ))
        (show (0 : Fin 2) ≤ 1 by decide) (show (1 : Fin 2) ≤ 1 by decide))
      _ _ (htop := ι₁_top_face (lower_top hinj hm a f' γ) (SimplexCategory.σ 0))
      (hbot := fun _ => lower_bot hinj a f' γ ((hQ D.1).2 D.2) ((hQ D'.1).2 D'.2) _)
      _ (Prod.ext (map_readingEdge hinj hQ hm a f' γ (SimplexCategory.σ 0)) rfl) hτ]
  have e' : Λ.fn f =
      Λ.fn f ⋙ Λ.fn (𝟙 M) := by
    rw [LinearData.fn_id]
    rfl
  refine ⟨(ofFunctor_congr (Λ.good f) (IsCocontinuousLinear.comp (Λ.good f)
    (Λ.good (𝟙 M))) e').trans (Hom.ofFunctor_comp _ _ (Λ.good f) (Λ.good (𝟙 M))
    (IsCocontinuousLinear.comp (Λ.good f) (Λ.good (𝟙 M)))).symm, ?_⟩
  exact compCell_eq_eqToHom _ _ _ _ _ e' (Λ.triangleIso_unit_right rfl
    (c := Path.Homotopic.Quotient.mk α)
    (Category.comp_id f).symm (Path.Homotopic.Quotient.eq.2
      (homotopic_of_forall_eq fun _ => (Category.comp_id f).symm))
    e')

variable (hU : (sliceData Q m Λ).IsUnary)
  (h₁ : (sliceData Q m Λ).comap (endAt _ 1) = CellMap.constData _ (single p.value))

include hp in
/-- The leg of the cocone at a morphism. -/
theorem cocone_sliceData_leg (D : {D : C // P D}) (f : D.1 ⟶ M) :
    ((sliceData Q m Λ).cocone hU h₁).leg (readingVertex hinj hQ hm D f) ≍
      Hom.ofFunctor (C := asPr (L.value D)) (D := p.value)
        (p.col.cocone.leg D f)
        ⟨(p.isLinearLeg D f).additive, (p.isLinearLeg D f).linear,
          (p.isLinearLeg D f).preservesColimits⟩ :=
  (Transf.app_cast _ _ _).trans (congr_arg_heq Tri.hom₁₂
    (tri_sliceData_down hinj Λ hQ hm hp (𝟙 D.1) f
      ((Path.refl f).cast rfl (Category.id_comp f))))

include hp in
/-- The isomorphism of the cocone at an edge. -/
theorem cocone_sliceData_cell {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M)
    {f : D.1 ⟶ M} (γ : Path f (a ≫ f')) :
    ((sliceData Q m Λ).cocone hU h₁).cell (readingEdge hinj hQ hm a f' γ) ≍
      (sideTriangle p (Path.Homotopic.Quotient.mk γ)).cell := by
  exact (cocone_cell_heq_downIso _ hU h₁ _ (isUnit_sliceData_up hinj Λ hQ hm a f' γ)).trans
    (congr_arg_heq Tri.cell (tri_sliceData_down hinj Λ hQ hm hp a f' γ))

end FactorizationHomology.Bridge

end
