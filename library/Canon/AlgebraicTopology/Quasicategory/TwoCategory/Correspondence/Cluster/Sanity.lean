import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Cluster
import Mathlib.Analysis.Convex.Segment
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.ComposableArrows.Basic

universe v u

open CategoryTheory Opposite

namespace CategoryTheory.ClusterSanity

/-- The full rectangle `{0,…,m} × {0,…,n}` as a cluster. -/
def rect (m n : ℕ) : Cluster := ⟨m, n, Set.univ, fun _ _ => trivial⟩

/-- The basic cluster of Gaitsgory–Rozenblyum: the full square `{0,1} × {0,1}`, with triple
`([1] × [1], vertical edges, horizontal edges)`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §2.6.2. -/
def square : Cluster := rect 1 1

/-- Test (the square `{0,1} × {0,1}`): the arrow `(0,0) → (1,0)` of the square is vertical and
not horizontal (the first coordinate is the vertical one). -/
theorem rect_vert_not_horiz
    (f : (⟨(0, 0), trivial⟩ : (rect 1 1).Shape) ⟶ ⟨(1, 0), trivial⟩) :
    (rect 1 1).vert f ∧ ¬ (rect 1 1).horiz f :=
  ⟨rfl, fun h => (by decide : (0 : Fin 2) ≠ 1) h⟩

/-- Non-instance: `{(0,0), (0,2)} ⊆ {0} × {0,1,2}` is not convex (it misses `(0,1)`). -/
theorem not_isConvex_gap : ¬ Cluster.IsConvex ({(0, 0), (0, 2)} : Set (Fin 1 × Fin 3)) := by
  intro h
  have hm : Cluster.toPlane ((0, 1) : Fin 1 × Fin 3) ∈ segment ℝ
      (Cluster.toPlane ((0, 0) : Fin 1 × Fin 3)) (Cluster.toPlane ((0, 2) : Fin 1 × Fin 3)) :=
    ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by ext <;> simp [Cluster.toPlane]⟩
  have := h _ (segment_subset_convexHull (Set.mem_image_of_mem _ (by simp))
    (Set.mem_image_of_mem _ (by simp)) hm)
  simp at this

/-- `Q(1)` contains `(0,1)` (above the diagonal) and not `(1,0)` (below it). -/
theorem diag_one_mem :
    ((0, 1) : Fin 2 × Fin 2) ∈ (Cluster.diag 1).carrier ∧
      ((1, 0) : Fin 2 × Fin 2) ∉ (Cluster.diag 1).carrier :=
  ⟨show (0 : Fin 2) ≤ 1 by decide, show ¬ (1 : Fin 2) ≤ 0 by decide⟩

/-- Agreement: the underlying category of `Q(n)^{horiz-op}` is `([n] × [n]ᵒᵖ)^{≥dgnl}`. -/
theorem diag_horizOpShape (n : ℕ) : (Cluster.diag n).HorizOpShape = HalfGridShape n := rfl

section Grid

variable {C : Type u} [Category.{v} C] (T : AdmissibleTriple C)

/-- Agreement: a `Q(n)^{horiz-op}`-grid is exactly a half grid. -/
theorem isClusterGrid_diag_iff {n : ℕ} (c : HalfGridShape n ⥤ C) :
    T.IsClusterGrid (Cluster.diag n) c ↔ T.IsHalfGrid c := Iff.rfl

/-- Agreement: `Q(n)^{horiz-op}(C)^adm_{vert;horiz}` is `Grid^{≥n dgnl}(C)^adm_{vert;horiz}`. -/
theorem clusterGrid_diag (n : ℕ) : T.ClusterGrid (Cluster.diag n) = T.HalfGrid n := rfl

end Grid

section DefGrid

variable {C : Type u} [Category.{v} C] {T : AdmissibleTriple C} (K : CoAdmissibleClass T)

/-- Agreement: on the full rectangle, the objects of `def^Q_vert(C)` are those of the grid
category `…^{m,n}(C)`, namely the diagrams satisfying `IsDefGridVert`. -/
theorem isClusterDefGridVert_rect_iff {m n : ℕ} (c : (Fin (m + 1))ᵒᵖ × (Fin (n + 1))ᵒᵖ ⥤ C) :
    K.IsClusterDefGridVert (rect m n) (ObjectProperty.ι _ ⋙ c) ↔ K.IsDefGridVert c := by
  constructor
  · intro h
    exact ⟨fun {x y} a hx => h.adm_mem (x := ⟨x, trivial⟩) (y := ⟨y, trivial⟩)
        (ObjectProperty.homMk a) hx,
      fun {x y} a hx => h.coAdm_mem (x := ⟨x, trivial⟩) (y := ⟨y, trivial⟩)
        (ObjectProperty.homMk a) hx⟩
  · intro h
    exact ⟨fun a hx => h.adm_mem a.hom hx, fun a hx => h.coAdm_mem a.hom hx⟩

/-- Agreement: on the full rectangle, the generating 1-morphisms of `def^Q_vert(C)` are those of
the grid category on `[m]ᵒᵖ × [n]ᵒᵖ`, i.e. those given by `defGridVertHom m n`. -/
theorem clusterDefGridVertHom_rect_iff {m n : ℕ} {c c' : (Fin (m + 1))ᵒᵖ × (Fin (n + 1))ᵒᵖ ⥤ C}
    (α : c ⟶ c') :
    K.clusterDefGridVertHom (rect m n) (Functor.whiskerLeft (ObjectProperty.ι _) α) ↔
      K.defGridVertHom m n α := by
  constructor
  · rintro ⟨hv, hd⟩
    exact ⟨fun x => hv ⟨x, trivial⟩, fun x y a hx hg =>
      hd (x := ⟨x, trivial⟩) (y := ⟨y, trivial⟩) (ObjectProperty.homMk a) hx hg⟩
  · rintro ⟨hv, hd⟩
    exact ⟨fun x => hv x.obj, fun _ _ a hx hg => hd a.hom hx hg⟩

end DefGrid

/-- Every object of the underlying category of `Q(1)` lies on or above the diagonal; so
`(1,0)` is not an object. Catches an underlying category taken on all of `[m] × [n]` instead of
the full subcategory on `Q`.
Catalogue: ht-def-cluster. -/
theorem diag_one_shape_le (x : (Cluster.diag 1).Shape) : x.obj.1 ≤ x.obj.2 :=
  x.property

/-- Test (the square `{0,1} × {0,1}`): in `Q^{horiz-op}` the arrow `(0,1) → (0,0)` is horizontal
and the arrow `(0,0) → (1,0)` is not (horizontal arrows fix the first coordinate). Catches the
horizontal arrows of `Q^{horiz-op}` taken along the wrong (vertical) axis.
Catalogue: ht-con-the-admissible-grid-category-q-horiz-op-c-adm-vert-horiz-att. -/
theorem rect_horizOp_horizontal
    (f : (⟨(0, op 1), trivial⟩ : (rect 1 1).HorizOpShape) ⟶ ⟨(0, op 0), trivial⟩)
    (g : (⟨(0, op 0), trivial⟩ : (rect 1 1).HorizOpShape) ⟶ ⟨(1, op 0), trivial⟩) :
    Cluster.HorizOpShape.horizontal (rect 1 1) f ∧
      ¬ Cluster.HorizOpShape.horizontal (rect 1 1) g :=
  ⟨rfl, fun h => (by decide : (0 : Fin 2) ≠ 1) h⟩

namespace SchWitness

open AlgebraicGeometry Limits CategoryTheory.Prod

/-- Schemes with all maps vertical and horizontal and the proper maps admissible. -/
abbrev schemeTriple : AdmissibleTriple Scheme.{0} where
  vert := ⊤
  horiz := ⊤
  adm := @IsProper
  adm_le_vert := le_top
  adm_le_horiz := le_top
  adm_isStableUnderBaseChangeAgainst_vert :=
    (MorphismProperty.isStableUnderBaseChangeAgainst_top_iff _).2 IsProper.isStableUnderBaseChange
  adm_isStableUnderBaseChangeAgainst_horiz :=
    (MorphismProperty.isStableUnderBaseChangeAgainst_top_iff _).2 IsProper.isStableUnderBaseChange
  adm_hasOfPostcompProperty := ⟨fun f g hg hfg => by
    have := hg; have := hfg; exact IsProper.of_comp f g⟩

/-- GR's co-admissible class of open immersions in schemes, over the proper maps. -/
def schOpen : CoAdmissibleClass schemeTriple where
  coAdm := @IsOpenImmersion
  coAdm_le_horiz := le_top
  horiz_hasOfPostcompProperty := ⟨fun _ _ _ _ => trivial⟩
  mono_of_adm_of_coAdm _ _ f hf := by
    have : IsOpenImmersion f := hf.2
    exact (inferInstance : Mono f)

/-- The open immersion `D(2) = Spec ℤ[1/2] → Spec ℤ`; it is not proper. -/
noncomputable def invertTwo :
    Spec (CommRingCat.of (Localization.Away (2 : ℤ))) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))

/-- `invertTwo` is an open immersion. -/
instance isOpenImmersion_invertTwo : IsOpenImmersion invertTwo :=
  IsOpenImmersion.of_isLocalization (S := Localization.Away (2 : ℤ)) (2 : ℤ)

/-- The zero section `Spec ℤ → 𝔸¹_ℤ = Spec ℤ[x]`, `x ↦ 0`; a closed immersion. -/
noncomputable def zeroSection :
    Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (Polynomial ℤ)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff (R := ℤ)))

/-- `zeroSection` is a closed immersion. -/
instance isClosedImmersion_zeroSection : IsClosedImmersion zeroSection :=
  IsClosedImmersion.spec_of_surjective _ Polynomial.constantCoeff_surjective

/-- The square on `[1] × [1]` (coordinates `(p, q)`): the row `p = 0` is `D(2) → 𝔸¹_ℤ`, the row
`p = 1` the zero section; the column `q = 0` is `D(2) ↪ Spec ℤ`, the column `q = 1` is
`𝟙 𝔸¹_ℤ`. -/
noncomputable def schSquare : Fin 2 × Fin 2 ⥤ Scheme.{0} :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (ComposableArrows.homMk₁
    (F := ComposableArrows.mk₁ (invertTwo ≫ zeroSection))
    (G := ComposableArrows.mk₁ zeroSection) invertTwo (𝟙 _) (Category.comp_id _).symm))

/-- On the region `q ≤ p`, the maps of `schSquare` in `p` are open immersions and those in `q`
are proper. -/
theorem schSquare_map_mem {p q : Fin 2 × Fin 2} (u : p ⟶ q) :
    (p.2 = q.2 → IsOpenImmersion (schSquare.map u)) ∧
      (p.1 = q.1 → q.2 ≤ q.1 → IsProper (schSquare.map u)) := by
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  obtain ⟨u₁, u₂⟩ := u
  have hi : i ≤ i' := leOfHom u₁
  have hj : j ≤ j' := leOfHom u₂
  change (j = j' → IsOpenImmersion (_ ≫ _)) ∧ (i = i' → j' ≤ i' → IsProper (_ ≫ _))
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j'
  all_goals first
    | exact absurd hi (by decide)
    | exact absurd hj (by decide)
    | skip
  all_goals
    rw [show u₁ = homOfLE hi from Subsingleton.elim _ _, show u₂ = homOfLE hj from
      Subsingleton.elim _ _]
    refine ⟨fun h => ?_, fun h h' => ?_⟩
  all_goals first
    | exact absurd h (by decide)
    | exact absurd h' (by decide)
    | skip
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, homOfLE_refl, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
  all_goals try erw [Category.id_comp]
  all_goals try erw [Category.comp_id]
  all_goals first
    | infer_instance
    | exact (inferInstance : IsOpenImmersion invertTwo)
    | exact (inferInstance : IsProper zeroSection)
    | exact MorphismProperty.id_mem (@IsOpenImmersion) _
    | exact MorphismProperty.id_mem (@IsProper) _
    | apply MorphismProperty.id_mem
    | exact schemeTriple.adm.id_mem _

/-- The order reversal `[1]ᵒᵖ → [1]`, `i ↦ 1 - i`. -/
def revFin : (Fin 2)ᵒᵖ ⥤ Fin 2 where
  obj i := i.unop.rev
  map a := homOfLE (Fin.rev_le_rev.2 (leOfHom a.unop))

/-- The diagram on `Q(1)ᵒᵖ`, `c_{i,j} = schSquare (1 - i, 1 - j)`: `c_{1,1} = D(2)`,
`c_{0,1} = Spec ℤ`, `c_{0,0} = 𝔸¹_ℤ`. -/
noncomputable def diagOneDiagram : (Cluster.diag 1).OpShape ⥤ Scheme.{0} :=
  ObjectProperty.ι _ ⋙ revFin.prod revFin ⋙ schSquare

end SchWitness

open SchWitness CategoryTheory.Prod in
/-- An object of `def^{Q(1)}_vert(Sch)` for the open immersions over the proper maps, on GR's
cluster `Q(1) = ([1] × [1])^{≥dgnl}` (vol. I, Ch. 7, §2.6.4): its map in `i` (for `j = 1`) is the
open immersion `D(2) ↪ Spec ℤ`, which is not proper, its map in `j` (for `i = 0`) the zero section
`Spec ℤ → 𝔸¹_ℤ`, a closed immersion that is not an isomorphism.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.3 (with the class of §5.1.3 and the cluster
of §2.6.4).
Catalogue: ht-def-cluster-indexed-diagram-category-def-q-vert-c. -/
theorem diagOne_prepWitness : schOpen.IsClusterDefGridVert (Cluster.diag 1) diagOneDiagram where
  adm_mem {_ y} a h := (schSquare_map_mem (revFin.map a.hom.1 ×ₘ revFin.map a.hom.2)).2
    (congrArg (fun i : (Fin 2)ᵒᵖ => i.unop.rev) h) (Fin.rev_le_rev.2 y.property)
  coAdm_mem a h := (schSquare_map_mem (revFin.map a.hom.1 ×ₘ revFin.map a.hom.2)).1
    (congrArg (fun j : (Fin 2)ᵒᵖ => j.unop.rev) h)

end CategoryTheory.ClusterSanity
