/-
Universal cocones read from maps that make colimit cocones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.ReadKan

/-!
# Colimit cocones of maps and universal cocones with an action of paths

A map on the underlying ∞-category of an operadic nerve that has, on the objects with a property,
the triangles of a functor on them reads as that functor.  If it makes a colimit cocone on the part
over an object that is not large, the cocone with an action of paths whose triangles it has there
is universal.

* `coconeTriangle`: the triangle of a cocone with an action of paths at a factorisation and a
  class of paths.
* `mapData`, `tri_mapData`: the data of a map on the tautological cocone and their triangles.
* `comap_sliceData_eq_mapData`: at the lower end they are those of chosen values.
* `isUniversal_of_isColimitCocone_map`: the universality.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open OperadicNerve PrTensor PrTensor.PrOp.Fam DiskFunctor LinearStructure CellMap

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {k : Type w} [CommRing k] {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P}
  {L : F.LinearStructure k} {Large : C → Prop}

/-- The triangle of a cocone with linear legs at a factorisation and a class of paths. -/
def coconeTriangle {M : C} {E : Pr.{w, w, w + 1} k} (G : F.PathCocone M E.carrier)
    (hlin : ∀ D f, L.IsLinearLeg (E := asPresentable E) (G.cocone.leg D f))
    {D D' : {D : C // P D}} {a : D.1 ⟶ D'.1} {f' : D'.1 ⟶ M} {f : D.1 ⟶ M}
    (c : Path.Homotopic.Quotient f (a ≫ f')) : Tri k :=
  ⟨single (asPr (L.value D)), single (asPr (L.value D')), single E,
    Hom.ofFunctor (C := asPr (L.value D)) (D := asPr (L.value D')) ((F.map D D').obj ⟨a⟩)
      ⟨L.map_additive a, L.map_linear a, L.map_preservesColimits a⟩,
    Hom.ofFunctor (C := asPr (L.value D')) (D := E) (G.cocone.leg D' f')
      ⟨(hlin D' f').additive, (hlin D' f').linear, (hlin D' f').preservesColimits⟩,
    Hom.ofFunctor (C := asPr (L.value D)) (D := E) (G.cocone.leg D f)
      ⟨(hlin D f).additive, (hlin D f).linear, (hlin D f).preservesColimits⟩,
    compCell (A := asPr (L.value D)) (B := asPr (L.value D')) (D := E)
      (H := G.cocone.leg D f) (F := (F.map D D').obj ⟨a⟩) (G := G.cocone.leg D' f')
      ⟨(hlin D f).additive, (hlin D f).linear, (hlin D f).preservesColimits⟩
      ⟨L.map_additive a, L.map_linear a, L.map_preservesColimits a⟩
      ⟨(hlin D' f').additive, (hlin D' f').linear, (hlin D' f').preservesColimits⟩
      (G.classMove D c ≪≫ G.cocone.cell a f' (a ≫ f') rfl)⟩

variable (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))
  {Q : Set ((OperadicNerve U hC) _⦋0⦌)} {M : C}
  {m : (underlying (proj U hC) : SSet.{w + 2}) _⦋0⦌}
  (Ψ : (underlying (proj U hC) : SSet.{w + 2}) ⟶ PrOp.{w} k)

variable (Q m) in
/-- The data of a map on the tautological cocone over an object. -/
abbrev mapData : CellMap k (fullOver Q m ⊗ Δ[1]) :=
  CellMap.ofHom (subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m ≫ Ψ)

/-- The triangle of the data of a map at a prism is that of its value there. -/
theorem tri_mapData {u v x : (fullOver Q m ⊗ Δ[1]) _⦋0⦌} {e₀₁ : SSet.Edge u v}
    {e₁₂ : SSet.Edge v x} {e₀₂ : SSet.Edge u x} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) {l : ℕ}
    (f : Fin 3 × Fin 2 →o Fin (l + 1)) (τ : (underlying (proj U hC) : SSet.{w + 2}) _⦋l⦌)
    {htop : _} {hbot : _} (ε : ⦋2⦌ ⟶ ⦋1⦌)
    (ht : t.simplex = (prismSimplex (Q := Q) m f τ htop hbot, SSet.stdSimplex.objEquiv.symm ε))
    {σ : (underlying (proj U hC) : SSet.{w + 2}) _⦋2⦌}
    (hσ : (underlying (proj U hC) : SSet.{w + 2}).map (cylShape f ε).op τ = σ) :
    (mapData Q m Ψ).tri t =
      imageTri Ψ σ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) := by
  refine (tri_ofHom _ t).trans ?_
  have e : (subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m).app (op ⦋2⦌) t.simplex =
      σ := by
    rw [ht]
    exact (cocone_app_prismSimplex f τ ε).trans hσ
  rw [← e]
  rfl

variable (hQ : ∀ N, pt U hC N ∈ Q ↔ P N) (hm : m.1 = pt U hC M)

/-- The triangle of the data of a map at the lower vertices over an edge. -/
theorem tri_mapData_down {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
    (γ : Path f (a ≫ f')) :
    (mapData Q m Ψ).tri (cylTri (SSet.Edge.CompStruct.compId (readingEdge hinj hQ hm a f' γ))
        (show (0 : Fin 2) ≤ 0 by decide) (show (0 : Fin 2) ≤ 1 by decide)) =
      imageTri Ψ (underTriangle hinj a f' γ)
        (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) := by
  refine tri_mapData Ψ _
    (lowerShape.comp ((SimplexCategory.σ (1 : Fin 2)).toOrderHom.prodMap OrderHom.id))
    (underTriangle hinj a f' γ)
    (htop := ι₁_top_face (lower_top hinj hm a f' γ) (SimplexCategory.σ 1))
    (hbot := fun i => lower_bot hinj a f' γ ((hQ D.1).2 D.2) ((hQ D'.1).2 D'.2) _)
    (SimplexCategory.mkOfLeComp (n := 1) 0 0 1 (by decide) (by decide)) ?_ ?_
  · exact Prod.ext (map_readingEdge hinj hQ hm a f' γ (SimplexCategory.σ 1)) rfl
  · refine (map_op_congr _ (?_ : _ = 𝟙 ⦋2⦌)).trans ?_
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
    · rw [op_id, CategoryTheory.Functor.map_id]
      rfl

/-- The triangle of the data of a map at the upper vertices over an edge is a unit. -/
theorem isUnit_mapData_up {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
    (γ : Path f (a ≫ f')) :
    ((mapData Q m Ψ).tri (cylTri (SSet.Edge.CompStruct.idComp (readingEdge hinj hQ hm a f' γ))
      (show (0 : Fin 2) ≤ 1 by decide) (show (1 : Fin 2) ≤ 1 by decide))).IsUnit := by
  have hτ : (underlying (proj U hC) : SSet.{w + 2}).map
      (cylShape (lowerShape.comp ((SimplexCategory.σ (0 : Fin 2)).toOrderHom.prodMap OrderHom.id))
        (SimplexCategory.mkOfLeComp (n := 1) 0 1 1 (by decide) (by decide))).op
        (underTriangle hinj a f' γ) =
      (underlying (proj U hC) : SSet.{w + 2}).map (SimplexCategory.σ 1).op
        ((ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
    rw [← (edgeAt_underTriangle hinj a f' γ).2.2]
    refine (map_op_congr _ (?_ : _ = SimplexCategory.σ (1 : Fin 2) ≫
      SimplexCategory.mkOfLe (n := 2) 0 2 (by decide))).trans ?_
    · exact SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
    · exact (congrArg (fun g => (underlying (proj U hC) : SSet.{w + 2}).map g _)
        (op_comp)).trans (Functor.map_comp_apply _ _ _ _)
  rw [tri_mapData Ψ
      (cylTri (SSet.Edge.CompStruct.idComp (readingEdge hinj hQ hm a f' γ))
        (show (0 : Fin 2) ≤ 1 by decide) (show (1 : Fin 2) ≤ 1 by decide))
      _ _ (htop := ι₁_top_face (lower_top hinj hm a f' γ) (SimplexCategory.σ 0))
      (hbot := fun _ => lower_bot hinj a f' γ ((hQ D.1).2 D.2) ((hQ D'.1).2 D'.2) _)
      _ (Prod.ext (map_readingEdge hinj hQ hm a f' γ (SimplexCategory.σ 0)) rfl) hτ]
  refine (iff_of_eq (congrArg Tri.IsUnit (imageTri_map_eq Ψ (SimplexCategory.σ (1 : Fin 2)) _ _ _
    (q := Fin.zero_le (1 : Fin 2)) (q' := le_refl 1) rfl rfl rfl))).2 ?_
  exact isUnit_tri_refl_right (imageData Ψ _) _

variable (hL : ∀ {M N : C}, (M ⟶ N) → Large M → Large N) (pick : ∀ M, L.Pick Large M)
  (hP : ∀ D : {D : C // P D}, ¬ Large D.1)
  (hpick : ∀ D : {D : C // P D}, pick D.1 = Pick.taut D (hP D)) (hF : F.IsStrictId)
  (hread : ∀ {D D' D'' : {D : C // P D}} (a : D.1 ⟶ D'.1) (b : D'.1 ⟶ D''.1) {c : D.1 ⟶ D''.1}
    (α : Path c (a ≫ b)),
    imageTri Ψ (underTriangle hinj a b α) (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2) =
      sideTriangle (Pick.taut (L := L) (Large := Large) D'' (hP D''))
        (Path.Homotopic.Quotient.mk α))

variable (m) in
include hinj hQ hpick hF hread in
/-- At the lower end the data of a map that reads as the functor are those of chosen values. -/
theorem comap_sliceData_eq_mapData :
    (sliceData Q m (linearData hL pick)).comap (endAt _ 0) =
      (mapData Q m Ψ).comap (endAt _ 0) := by
  let j := ((fullSubcomplex _ Q).preimage (underlying (proj U hC)).ι).ι
  have key : j ≫ (linearData hL pick).toPrOp U = j ≫ Ψ :=
    LinearData.comp_toPrOp_eq _ j _ fun σ => by
      obtain ⟨N₀, N₁, N₂, a, b, c, α, hσ⟩ := exists_eq_underTriangle hinj (j.app (op ⦋2⦌) σ)
      obtain ⟨v₀, v₁, v₂⟩ := vertex_underTriangle (U := U) (hC := hC) hinj a b α
      have hv : ∀ i : Fin 3, ((underlying (proj U hC) : SSet.{w + 2}).map
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op (j.app (op ⦋2⦌) σ)).1 ∈ Q :=
        fun i => σ.2 (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)
      rw [hσ] at hv
      have h₀ : pt U hC N₀ ∈ Q := Set.mem_of_eq_of_mem (congrArg Subtype.val v₀).symm (hv 0)
      have h₁ : pt U hC N₁ ∈ Q := Set.mem_of_eq_of_mem (congrArg Subtype.val v₁).symm (hv 1)
      have h₂ : pt U hC N₂ ∈ Q := Set.mem_of_eq_of_mem (congrArg Subtype.val v₂).symm (hv 2)
      let D : {D : C // P D} := ⟨N₀, (hQ N₀).1 h₀⟩
      let D' : {D : C // P D} := ⟨N₁, (hQ N₁).1 h₁⟩
      let D'' : {D : C // P D} := ⟨N₂, (hQ N₂).1 h₂⟩
      refine Eq.trans ?_ ((hread (D := D) (D' := D') (D'' := D'') a b α).symm.trans ?_)
      · rw [hσ]
        refine ((linearData hL pick).tri_simplexData_underTriangle hinj a b α).trans ?_
        refine (extendsCocone_linearData hL pick hP hpick hF N₂ (D := D) (D' := D')
          (Path.Homotopic.Quotient.mk α)).trans ?_
        exact congrArg (fun p => sideTriangle (D := D) (D' := D') p
          (Path.Homotopic.Quotient.mk α)) (hpick D'')
      · exact congrArg (fun τ => imageTri Ψ τ (i := 0) (j := 1) (l := 2) (by decide) (by decide))
          hσ.symm
  refine (ofHom_comp _ _).symm.trans (Eq.trans (congrArg CellMap.ofHom ?_) (ofHom_comp _ _))
  change SSet.ι₀ ≫ subcomplexOverCocone _ _ m ≫ _ = SSet.ι₀ ≫ subcomplexOverCocone _ _ m ≫ _
  simp only [← Category.assoc, ι₀_subcomplexOverCocone, ← subcomplexOverForget_ι]
  simp only [Category.assoc]
  exact congrArg (subcomplexOverForget _ _ m ≫ ·) key

include hinj hQ hm hL hpick hF hread in
/-- **Colimit cocones give universal cocones.**  If a map that reads as the functor makes a colimit
cocone on the part over an object that is not large, a cocone with linear legs whose triangles it
has there is universal. -/
theorem isUniversal_of_isColimitCocone_map (hM : ¬ Large M) {E : Pr.{w, w, w + 1} k}
    (G : F.PathCocone M E.carrier)
    (hlin : ∀ D f, L.IsLinearLeg (E := asPresentable E) (G.cocone.leg D f))
    (htri : ∀ {D D' : {D : C // P D}} (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) {f : D.1 ⟶ M}
      (γ : Path f (a ≫ f')),
      imageTri Ψ (underTriangle hinj a f' γ) (by decide : (0 : Fin 3) ≤ 1)
          (by decide : (1 : Fin 3) ≤ 2) =
        coconeTriangle G hlin (Path.Homotopic.Quotient.mk γ))
    (hE : PrOp.family (Ψ.app (op ⦋0⦌) m) = single E)
    {h : fullOver Q m ⊗ Δ[1] ⟶ (underlying (PrOp.proj.{w} k) : SSet.{w + 2})}
    {x : (underlying (PrOp.proj.{w} k) : SSet.{w + 2}) _⦋0⦌}
    (hh : h ≫ (underlying (PrOp.proj k)).ι =
      subcomplexOverCocone (proj U hC) (fullSubcomplex _ Q) m ≫ Ψ)
    (hxv : x.1 = Ψ.app (op ⦋0⦌) m) (hx : IsColimitCocone h x) :
    L.IsUniversal (D := asPresentable E) G := by
  have hT := comap_sliceData_eq_mapData hinj m Ψ hQ hL pick hP hpick hF hread
  let R := (sliceReading hinj (linearData hL pick) hP
    (fun D => hpick D ▸ extendsCocone_linearData hL pick hP hpick hF D.1) hQ hm).congr hT
  have hE' : (CellMap.ofHom (underlying (PrOp.proj.{w} k)).ι).obj x = single E := by
    rw [CellMap.obj_eq_family, CellMap.toHom_ofHom]
    exact (congrArg PrOp.family hxv).trans hE
  have e₁ : SSet.ι₁ ≫ h = SSet.const x := hx.1
  have e : CellMap.ofHom (h ≫ (underlying (PrOp.proj k)).ι) = mapData Q m Ψ :=
    congrArg CellMap.ofHom hh
  have hU : (mapData Q m Ψ).IsUnary := e ▸ isUnary_ofHom_ι h
  have h₁ : (mapData Q m Ψ).comap (endAt _ 1) = CellMap.constData _ (single E) := by
    rw [← e, ← hE']
    exact CellMap.exists_const h e₁
  let H := (mapData Q m Ψ).cocone hU h₁
  have hH : H.IsUniversal := by
    have key : ∀ {D : CellMap k (fullOver Q m ⊗ Δ[1])} (hU : D.IsUnary)
        (h₁ : D.comap (endAt _ 1) = CellMap.constData _ (single E)),
        CellMap.ofHom (h ≫ (underlying (PrOp.proj k)).ι) = D → (D.cocone hU h₁).IsUniversal := by
      rintro D hU h₁ rfl
      exact isUniversal_of_isColimitCocone h h₁ hE' hx
    exact key hU h₁ e
  have hu : L.IsUniversal (D := asPresentable E) (R.pathCocone H hF) :=
    isUniversal_pathCocone_sliceReading hinj hL pick hP hpick hF hQ hm hM hT hH
  let r : SliceReading.Reads R H G := SliceReading.readsOfHEqCocone R G hlin H
    (fun D f => (Transf.app_cast _ _ _).trans (congr_arg_heq Tri.hom₁₂
      ((tri_mapData_down hinj Ψ hQ hm (𝟙 D.1) f
        ((Path.refl f).cast rfl (Category.id_comp f))).trans (htri _ _ _))))
    (fun {D D'} a f' f γ =>
      (cocone_cell_heq_downIso _ hU h₁ _ (isUnit_mapData_up hinj Ψ hQ hm a f' γ)).trans
        (congr_arg_heq Tri.cell ((tri_mapData_down hinj Ψ hQ hm a f' γ).trans (htri a f' γ))))
  obtain ⟨n, -⟩ := (SliceReading.readsPathCocone hF H).exists_iso r (𝟙 H)
  exact hu.of_inverse (𝟙 (asPresentable E)) (inferInstanceAs (𝟭 E.carrier).IsEquivalence)
    (𝟙 _) (PathCocone.postcompId _ ≪≫ n) (PathCocone.postcompId _ ≪≫ n.symm)

end FactorizationHomology.Bridge

end
