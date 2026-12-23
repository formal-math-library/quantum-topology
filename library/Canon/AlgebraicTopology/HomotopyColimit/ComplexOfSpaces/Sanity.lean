import Canon.AlgebraicTopology.HomotopyColimit.ComplexOfSpaces

universe u

open CategoryTheory Opposite Simplicial unitInterval Limits ContinuousMap
open CategoryTheory.SemiSimplicialObject

namespace TopCat.ComplexOfSpaces.Sanity

/-- For a single map `f = F.hom`, the iterated mapping cylinder `M(f)` is the mapping cylinder `Mf`.
Catalogue: ht-con-iterated-mapping-cylinder-m-f1-fn. -/
theorem iteratedMappingCylinder_one (F : ComposableArrows TopCat.{u} 1) :
    (F.iteratedMappingCylinder).1 = TopCat.of (AttachingMappingCylinder F.hom.hom) := by
  simp only [ComposableArrows.iteratedMappingCylinder]
  rfl

/-- Over the face `{1, 2}` of `M(f₁, f₂)` sits `X₁` (the free end of `M(f₂)`), embedded injectively
and projecting to `X₂` by `f₂`. Catalogue: ht-con-iterated-mapping-cylinder-m-f1-fn. -/
theorem iteratedMappingCylinder_two_face (F : ComposableArrows TopCat.{u} 2) :
    ∃ ι : F.obj 1 → (F.iteratedMappingCylinder).1, Function.Injective ι ∧
      ∀ y, (F.iteratedMappingCylinder).2 (ι y) = (F.map' 1 2) y := by
  refine ⟨fun y ↦ Quot.mk _ (.inr (Quot.mk _ (.inl y), 0)), fun y y' h ↦ ?_, fun _ ↦ rfl⟩
  let G : (F.iteratedMappingCylinder).1 → Option (F.δlast.iteratedMappingCylinder).1 :=
    Quot.lift (Sum.elim (fun _ ↦ none) fun p ↦ if (p.2 : ℝ) = 0 then some p.1 else none)
      (by rintro _ _ ⟨a⟩; simp)
  have h1 := congrArg G h
  simp only [G, Sum.elim_inr, Set.Icc.coe_zero, ↓reduceIte] at h1
  exact congrArg (F.δlast.iteratedMappingCylinder).2 (Option.some.inj h1)

/-- Over the face `{0, 2}` of `M(f₁, f₂)` sits `M(f₂ f₁)`, embedded continuously and injectively by
`[x, t] ↦ [[x, 0], t]`, `z ↦ z`, compatibly with the projections to `X₂`.
Catalogue: ht-con-iterated-mapping-cylinder-m-f1-fn. -/
theorem iteratedMappingCylinder_two_face02 (F : ComposableArrows TopCat.{u} 2) :
    ∃ ι : (F.map' 0 2).hom.AttachingMappingCylinder → (F.iteratedMappingCylinder).1,
      Continuous ι ∧ Function.Injective ι ∧
        ∀ p, (F.iteratedMappingCylinder).2 (ι p) = AttachingMappingCylinder.proj _ p := by
  have hf (a : F.obj 0) : (F.map' 1 2) ((F.map' 0 1) a) = (F.map' 0 2) a :=
    (ConcreteCategory.congr_hom (F.map'_comp 0 1 2) a).symm
  let M1 := (F.δlast.iteratedMappingCylinder).1
  let g : M1 → F.right := fun m ↦ (F.map' 1 2) ((F.δlast.iteratedMappingCylinder).2 m)
  let m0 : C(F.obj 0, M1) := AdjunctionSpace.inr.comp ⟨fun x ↦ (x, 0), by fun_prop⟩
  let ι : C((F.map' 0 2).hom.AttachingMappingCylinder, (F.iteratedMappingCylinder).1) :=
    AdjunctionSpace.desc AdjunctionSpace.inl (AdjunctionSpace.inr.comp (m0.prodMap (.id I)))
      fun a ↦ (Quot.sound (AdjunctionSpace.Rel.glue (m0 a))).trans
        (congrArg (fun z ↦ Quot.mk _ (Sum.inl z)) (hf a))
  refine ⟨ι, ι.continuous, fun p q h ↦ ?_, ?_⟩
  · let H (t : I) : M1 → Option (F.map' 0 2).hom.AttachingMappingCylinder :=
      Quot.lift (Sum.elim (fun _ ↦ none)
        fun p ↦ if (p.2 : ℝ) = 0 then some (Quot.mk _ (.inr (p.1, t))) else none)
        (by rintro _ _ ⟨a⟩; simp)
    let G : (F.iteratedMappingCylinder).1 → Option (F.map' 0 2).hom.AttachingMappingCylinder :=
      Quot.lift (Sum.elim (fun z ↦ some (Quot.mk _ (.inl z)))
        fun q ↦ if (q.2 : ℝ) = 1 then some (Quot.mk _ (.inl (g q.1))) else H q.2 q.1)
        (by rintro _ _ ⟨m⟩; exact if_pos Set.Icc.coe_one)
    have hG : ∀ p, G (ι p) = some p := by
      rintro ⟨z | ⟨x, t⟩⟩
      · rfl
      · by_cases ht : (t : ℝ) = 1
        · have ht' : t = 1 := Subtype.ext ht
          subst ht'
          exact (if_pos Set.Icc.coe_one).trans (congrArg some
            ((congrArg (fun z ↦ Quot.mk _ (Sum.inl z)) (hf x)).trans
              (Quot.sound (AdjunctionSpace.Rel.glue x)).symm))
        · exact (if_neg ht).trans (if_pos Set.Icc.coe_zero)
    exact Option.some.inj ((hG p).symm.trans ((congrArg G h).trans (hG q)))
  · rintro ⟨z | ⟨x, t⟩⟩
    · rfl
    · exact hf x

/-- The one-point semi-simplicial set: one simplex in each dimension. -/
def point : SemiSimplexCategoryᵒᵖ ⥤ Type := (Functor.const _).obj PUnit

/-- The diagram `Bool` with `not` on the loop of the one-point semi-simplicial set. -/
def notDiagram : OneSkeleton point ⥤q TopCat.{0} where
  obj _ := TopCat.of Bool
  map _ := TopCat.ofHom ⟨not, continuous_of_discreteTopology⟩

/-- The complex of spaces `Bool` with the constant map `true` on the loop (idempotent). -/
def constComplex : ComplexOfSpaces point where
  obj _ := TopCat.of Bool
  map _ := TopCat.ofHom (ContinuousMap.const _ true)
  map_comp_map _ := by ext; rfl

/-- Hatcher's example: over a base with no 2-simplices (a graph) every diagram of spaces on the
1-skeleton is a complex of spaces. Catalogue: ht-def-complex-of-spaces. -/
theorem complexOfSpaces_of_isEmpty (Γ : SemiSimplexCategoryᵒᵖ ⥤ Type u)
    [IsEmpty (Γ.obj (op ⦋2⦌ₛ))] (X : OneSkeleton Γ ⥤q TopCat.{u}) :
    ∃ Y : ComplexOfSpaces Γ, Y.toPrefunctor = X :=
  ⟨⟨X, fun s ↦ isEmptyElim s⟩, rfl⟩

/-- Over the one-point base the 2-simplex forces the loop map to be idempotent, so `not` on `Bool`
is not a complex of spaces. Catalogue: ht-def-complex-of-spaces. -/
theorem not_complexOfSpaces_not : ¬ ∃ Y : ComplexOfSpaces point, Y.toPrefunctor = notDiagram := by
  rintro ⟨⟨P, hP⟩, rfl⟩
  have h := ConcreteCategory.congr_hom (hP PUnit.unit) true
  have h' : (true : Bool) = false := h
  exact absurd h' (by decide)

/-- `not` is not a self-map of the complex `(Bool, const true)`: the square over the loop fails.
Catalogue: ht-def-map-of-complexes-of-spaces. -/
theorem not_hom_not : ¬ ∃ f : constComplex.Hom constComplex,
    f.app PUnit.unit = TopCat.ofHom ⟨not, continuous_of_discreteTopology⟩ := by
  rintro ⟨f, hf⟩
  have h := f.naturality (v := PUnit.unit) (w := PUnit.unit) ⟨PUnit.unit, rfl, rfl⟩
  rw [hf] at h
  have h' : (false : Bool) = true := ConcreteCategory.congr_hom h true
  exact absurd h' (by decide)

/-- The identity family is a map of complexes of spaces.
Catalogue: ht-def-map-of-complexes-of-spaces. -/
theorem exists_hom_id {Γ : SemiSimplexCategoryᵒᵖ ⥤ Type u} (X : ComplexOfSpaces Γ) :
    ∃ f : X.Hom X, ∀ v, f.app v = 𝟙 _ :=
  ⟨⟨fun _ ↦ 𝟙 _, fun _ ↦ by simp⟩, fun _ ↦ rfl⟩

variable {V : Type u} [Quiver.{u} V]

/-- The walking arrow `src ⟶ tgt`, as a quiver with one arrow. -/
inductive ArrowQuiver : Type u
  | src
  | tgt

instance : Quiver.{u} ArrowQuiver.{u} where
  Hom a b := match a, b with
    | .src, .tgt => PUnit
    | _, _ => PEmpty

/-- The one-map diagram `f : A → B` on the walking arrow. -/
def arrowDiagram {A B : TopCat.{u}} (f : A ⟶ B) : ArrowQuiver.{u} ⥤q TopCat.{u} where
  obj
    | .src => A
    | .tgt => B
  map {a b} e := match a, b, e with
    | .src, .tgt, _ => f
    | .src, .src, e => PEmpty.elim e
    | .tgt, .src, e => PEmpty.elim e
    | .tgt, .tgt, e => PEmpty.elim e

/-- Hatcher's example: for a diagram with one map `f : A → B`, `ΔX` is the mapping cylinder `Mf`.
Catalogue: ht-def-homotopy-colimit-5. -/
theorem diagramRealization_arrowDiagram {A B : TopCat.{u}} (f : A ⟶ B) :
    Nonempty (DiagramRealization (arrowDiagram f) ≃ₜ f.hom.AttachingMappingCylinder) := by
  let X := arrowDiagram f
  let φv : (Σ v, X.obj v) → f.hom.AttachingMappingCylinder
    | ⟨.src, x⟩ => AdjunctionSpace.inr ((x : A), 0)
    | ⟨.tgt, y⟩ => AdjunctionSpace.inl (y : B)
  let φe : (Σ e : Σ v w : ArrowQuiver.{u}, v ⟶ w, X.obj e.1 × I) →
      f.hom.AttachingMappingCylinder
    | ⟨⟨.src, .tgt, _⟩, x, t⟩ => AdjunctionSpace.inr ((x : A), t)
    | ⟨⟨.src, .src, e⟩, _⟩ => PEmpty.elim e
    | ⟨⟨.tgt, .src, e⟩, _⟩ => PEmpty.elim e
    | ⟨⟨.tgt, .tgt, e⟩, _⟩ => PEmpty.elim e
  let Φ : DiagramRealization X → f.hom.AttachingMappingCylinder :=
    Quot.lift (Sum.elim φv φe) (by
      rintro _ _ (⟨e, x⟩ | ⟨e, x⟩)
      · rename_i v w
        cases v <;> cases w <;> first | exact PEmpty.elim e | rfl
      · rename_i v w
        cases v <;> cases w <;> first | exact PEmpty.elim e |
          exact Quot.sound (AdjunctionSpace.Rel.glue (x : A)))
  let Ψ : f.hom.AttachingMappingCylinder → DiagramRealization X :=
    Quot.lift (Sum.elim (fun y ↦ Quot.mk _ (.inl ⟨.tgt, y⟩))
      fun p ↦ Quot.mk _ (.inr ⟨⟨.src, .tgt, PUnit.unit⟩, p⟩))
      (by rintro _ _ ⟨a⟩; exact Quot.sound (.target (X := X) (v := .src) (w := .tgt) PUnit.unit a))
  refine ⟨⟨⟨Φ, Ψ, ?_, ?_⟩, ?_, ?_⟩⟩
  · rintro ⟨⟨v, x⟩ | ⟨⟨v, w, e⟩, x, t⟩⟩
    · cases v
      · exact Quot.sound (.source (X := X) (v := .src) (w := .tgt) PUnit.unit x)
      · rfl
    · cases v <;> cases w <;> first | exact PEmpty.elim e | rfl
  · rintro ⟨y | p⟩ <;> rfl
  · refine continuous_quot_lift _ (Continuous.sumElim (continuous_sigma fun v ↦ ?_)
      (continuous_sigma fun e ↦ ?_))
    · cases v
      · exact AdjunctionSpace.inr.continuous.comp (continuous_id.prodMk continuous_const)
      · exact AdjunctionSpace.inl.continuous
    · obtain ⟨v, w, e⟩ := e
      cases v <;> cases w <;> first | exact PEmpty.elim e | exact AdjunctionSpace.inr.continuous
  · exact continuous_quot_lift _ (Continuous.sumElim
      (continuous_quot_mk.comp (continuous_inl.comp continuous_sigmaMk))
      (continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk)))

/-- The vertex spaces sit disjointly and injectively in `ΔX` (unlike in `colim X`): the cylinders
are not collapsed onto their target ends. Catalogue: ht-def-homotopy-colimit-5. -/
theorem diagramRealization_inl_injective (X : V ⥤q TopCat.{u}) :
    Function.Injective fun p : Σ v, X.obj v ↦ (Quot.mk _ (.inl p) : DiagramRealization X) := by
  intro p q h
  let F : DiagramRealization X → Option (Σ v, X.obj v) :=
    Quot.lift (Sum.elim some fun c ↦ if (c.2.2 : ℝ) = 0 then some ⟨c.1.1, c.2.1⟩
      else if (c.2.2 : ℝ) = 1 then some ⟨c.1.2.1, X.map c.1.2.2 c.2.1⟩ else none)
      (by rintro _ _ (⟨e, x⟩ | ⟨e, x⟩) <;> simp)
  simpa [F] using congrArg F h

/-- The diagram of the one-point space with the identity on the loop of the one-point base. -/
def loopPoint : OneSkeleton point ⥤q TopCat.{0} where
  obj _ := TopCat.of PUnit
  map _ := 𝟙 _

/-- `ΔX → colim X` is not injective: for the one-point space on a loop, `ΔX` is a circle and
`colim X` a point, so the vertex and the middle of the loop's cylinder have the same image.
Catalogue: ht-con-canonical-map-x-colimx. -/
theorem toColimit_not_injective :
    ¬ Function.Injective (DiagramRealization.toColimit loopPoint) := by
  intro h
  let v : OneSkeleton point := PUnit.unit
  let e : v ⟶ v := ⟨PUnit.unit, rfl, rfl⟩
  let F : DiagramRealization loopPoint → Prop :=
    Quot.lift (Sum.elim (fun _ ↦ True) fun c ↦ (c.2.2 : ℝ) = 0 ∨ (c.2.2 : ℝ) = 1)
      (by rintro _ _ (⟨e, x⟩ | ⟨e, x⟩) <;> simp)
  have h1 := congrArg F (h (a₁ := Quot.mk _ (.inl ⟨v, PUnit.unit⟩))
    (a₂ := Quot.mk _ (.inr ⟨⟨v, v, e⟩, PUnit.unit, ⟨1 / 2, by norm_num, by norm_num⟩⟩)) rfl)
  norm_num [F] at h1

/-- `ΔX → colim X` is surjective. Catalogue: ht-con-canonical-map-x-colimx. -/
theorem toColimit_surjective (X : V ⥤q TopCat.{u}) :
    Function.Surjective (DiagramRealization.toColimit X) := by
  intro x
  obtain ⟨j, y, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget TopCat) (colimit.isColimit (Paths.lift X))) x
  exact ⟨Quot.mk _ (.inl ⟨j, y⟩), rfl⟩

/-- In `X_G`, over the 2-simplex `[g₁|g₂] = (1, g₁, g₂ g₁)` of `BG` the long edge `0 → 2` acts on
`X` by the product `g₂ g₁`. Catalogue: ht-con-complex-of-spaces-x-g-associated-to-a-group-action. -/
theorem ofMulAction_edge02 (G X : Type u) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (g₁ g₂ : G) (x : X) :
    (ComplexOfSpaces.ofMulAction G X).map (oneSkeletonEdge _
      (⟨![1, g₁, g₂ * g₁], rfl⟩ : (classifyingSpace G).obj (op ⦋2⦌ₛ)) 0 2 (by decide)) x =
      (g₂ * g₁) • x := by
  change ((g₂ * g₁) * 1⁻¹) • x = (g₂ * g₁) • x
  rw [inv_one, mul_one]

/-- The 1-simplices of `BG` are the elements of `G`, `[g] = (1, g)`.
Catalogue: ht-con-complex-of-spaces-x-g-associated-to-a-group-action. -/
theorem classifyingSpace_one_bijective (G : Type u) [Group G] :
    Function.Bijective fun x : (classifyingSpace G).obj (op ⦋1⦌ₛ) ↦ x.1 1 := by
  refine ⟨fun x y h ↦ Subtype.ext (funext fun k ↦ ?_), fun g ↦ ⟨⟨![1, g], rfl⟩, rfl⟩⟩
  fin_cases k
  · exact x.2.trans y.2.symm
  · exact h

/-- The cover of `Bool` by its two points. -/
def pointCover : Bool → Set Bool := fun b ↦ {b}

/-- The nerve of the cover of `Bool` by its points has no edge `{true, false}`.
Catalogue: ht-con-nerve-of-a-cover. -/
theorem pair_not_mem_nerve_pointCover :
    ({true, false} : Finset Bool) ∉ (Set.nerve pointCover).faces := by
  rintro ⟨-, x, hx⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.iInter_iInter_eq_or_left,
    Set.iInter_iInter_eq_left, pointCover, Set.mem_inter_iff, Set.mem_singleton_iff] at hx
  exact absurd (hx.1.symm.trans hx.2) (by decide)

/-- An empty member of the family gives no vertex of the nerve.
Catalogue: ht-con-nerve-of-a-cover. -/
theorem singleton_not_mem_nerve_of_empty {ι X : Type u} (U : ι → Set X) (i : ι) (h : U i = ∅) :
    ({i} : Finset ι) ∉ (Set.nerve U).faces := by
  rintro ⟨-, x, hx⟩
  simp [h] at hx

/-- The nerve of a family of copies of a nonempty `X` is the full simplex on `ι`.
Catalogue: ht-con-nerve-of-a-cover. -/
theorem nerve_univ {ι X : Type u} [Nonempty X] :
    (Set.nerve fun _ : ι ↦ (Set.univ : Set X)).faces = {S | S.Nonempty} := by
  ext S
  simp [Set.nerve]

/-- The vertex spaces of `X_U` for the cover of `Bool` by its points are one-point spaces (not
`Bool`). Catalogue: ht-con-complex-of-spaces-x-u-associated-to-a-cover. -/
theorem ofCover_pointCover_subsingleton
    (v : OneSkeleton (orderComplex (↥(Set.nerve pointCover))ᵒᵈ)) :
    Subsingleton ((ComplexOfSpaces.ofCover pointCover).obj v) := by
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨⟨i, hi⟩, -⟩ := (OrderDual.ofDual ((show Fin 1 ↪o _ from v) 0)).2
  exact Subtype.ext ((Set.mem_iInter₂.1 hx i hi).trans (Set.mem_iInter₂.1 hy i hi).symm)

/-- In `X_U` the space at the vertex `S` is the subspace `⋂_{i ∈ S} U i` of `X`, and every edge map
is the inclusion. Catalogue: ht-con-complex-of-spaces-x-u-associated-to-a-cover. -/
theorem ofCover_obj_map {ι X : Type u} [TopologicalSpace X] (U : ι → Set X)
    (v : OneSkeleton (orderComplex (↥(Set.nerve U))ᵒᵈ)) :
    Set.range (Subtype.val : (ComplexOfSpaces.ofCover U).obj v → X) =
        ⋂ i ∈ (OrderDual.ofDual ((show Fin 1 ↪o _ from v) 0)).1, U i ∧
      ∀ {w} (e : v ⟶ w) (y : (ComplexOfSpaces.ofCover U).obj v),
        Subtype.val ((ComplexOfSpaces.ofCover U).map e y) = Subtype.val y :=
  ⟨Subtype.range_coe, fun _ _ ↦ rfl⟩

/-- The base `sd N U` of `X_U` for the cover of `Bool` by its points has no 1-simplex: the faces of
the nerve are the two singletons, and no face strictly contains another.
Catalogue: ht-con-complex-of-spaces-x-u-associated-to-a-cover. -/
theorem ofCover_pointCover_noEdge :
    IsEmpty ((orderComplex (↥(Set.nerve pointCover))ᵒᵈ).obj (op ⦋1⦌ₛ)) := by
  constructor
  intro c'
  let c : Fin 2 ↪o (↥(Set.nerve pointCover))ᵒᵈ := c'
  have hlt : c 0 < c 1 := c.lt_iff_lt.2 (by decide)
  have key : ∀ S : ↥(Set.nerve pointCover), ∃ b, S.1 = {b} := by
    rintro ⟨S, hne, x, hx⟩
    refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun i hi ↦ ?_⟩⟩
    · obtain ⟨i, hi⟩ := hne
      have := Set.mem_iInter₂.1 hx i hi
      simp only [pointCover, Set.mem_singleton_iff] at this
      exact this ▸ hi
    · have := Set.mem_iInter₂.1 hx i hi
      simp only [pointCover, Set.mem_singleton_iff] at this
      exact this.symm
  have hss : (OrderDual.ofDual (c 1)).1 ⊂ (OrderDual.ofDual (c 0)).1 := hlt
  obtain ⟨a, ha⟩ := key (OrderDual.ofDual (c 0))
  obtain ⟨b, hb⟩ := key (OrderDual.ofDual (c 1))
  rw [hb, ha] at hss
  obtain ⟨h1, h2⟩ := hss
  obtain rfl : b = a := Finset.mem_singleton.1 (h1 (Finset.mem_singleton_self b))
  exact h2 le_rfl

end TopCat.ComplexOfSpaces.Sanity

namespace TopCat.ComplexOfSpaces.Sanity

/-- Hatcher's `X_G` for the group `ℝˣ` acting on itself by left translation (a free action): the
space `ℝˣ` at the one vertex of `B(ℝˣ)`, left multiplication by `g` on the edge `[g]`.
Original citation: Hatcher, Algebraic Topology, §4.G.
See more: Lurie, Higher Algebra. -/
def unitsTranslation : ComplexOfSpaces (classifyingSpace ℝˣ) :=
  ComplexOfSpaces.ofMulAction ℝˣ ℝˣ

/-- Hatcher's `X_G` for `ℝˣ` acting on `ℝ` by scaling: the space `ℝ` at the one vertex of `B(ℝˣ)`,
multiplication by `g` on the edge `[g]`.
Original citation: Hatcher, Algebraic Topology, §4.G.
See more: Lurie, Higher Algebra. -/
def unitsScaling : ComplexOfSpaces (classifyingSpace ℝˣ) :=
  ComplexOfSpaces.ofMulAction ℝˣ ℝ

/-- The map of complexes of spaces `(ℝˣ)_{ℝˣ} → ℝ_{ℝˣ}` over `B(ℝˣ)` given at the vertex by the
`ℝˣ`-equivariant inclusion `ℝˣ ⊆ ℝ`; the square over the edge `[g]` is `↑(g * z) = g * ↑z`.
Original citation: Hatcher, Algebraic Topology, §4.G.
See more: Lurie, Higher Algebra. -/
def unitsInclusion : unitsTranslation.Hom unitsScaling where
  app _ := TopCat.ofHom ⟨((↑) : ℝˣ → ℝ), Units.continuous_val⟩
  naturality e := by
    ext (z : ℝˣ)
    exact Units.val_mul (e.1.1 1) z

/-- The inclusion underlying `unitsInclusion` is injective and misses `0`, so it is not an
isomorphism of complexes of spaces. Catalogue: ht-def-map-of-complexes-of-spaces. -/
theorem unitsInclusion_app (v : OneSkeleton (classifyingSpace ℝˣ)) :
    Function.Injective (unitsInclusion.app v) ∧ ¬ Function.Surjective (unitsInclusion.app v) := by
  refine ⟨fun a b h ↦ Units.ext h, fun h ↦ ?_⟩
  obtain ⟨z, hz⟩ := h (0 : ℝ)
  exact z.ne_zero hz

end TopCat.ComplexOfSpaces.Sanity

