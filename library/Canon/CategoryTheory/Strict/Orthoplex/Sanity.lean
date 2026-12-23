import Canon.CategoryTheory.Strict.Orthoplex

open CategoryTheory

namespace AugmentedDirectedComplex.OrthoplexSanity

/-- The vertex of `D⁰`. -/
def vertex : PUnit.{1} × ℤ := (0, 1)

/-- The edge `e₀₁` of `D¹`. -/
def edge : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) := (0, (0, 1))

/-- The degenerate case `∅◇̄ = ∂D¹`: the two apexes have augmentation 1 and there is nothing in
positive degrees.
Catalogue: ht-con-antioriented-bicone. -/
theorem antiorientedBicone_empty :
    (antiorientedBicone empty).augmentation.hom ((0, 1, 0) : PUnit.{1} × ℤ × ℤ) = 1 ∧
      (antiorientedBicone empty).augmentation.hom ((0, 0, 1) : PUnit.{1} × ℤ × ℤ) = 1 ∧
      ∀ n, ∀ x y : (antiorientedBicone empty).complex.X (n + 1), x = y :=
  ⟨rfl, rfl, fun _ _ _ => Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _)
    (Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _) (Subsingleton.elim (α := PUnit.{1}) _ _))⟩

/-- In `D⁰◇̄` the anticone edge runs `u → x` (`∂(u ⋆̄ x) = x - u`) and the cone edge `x → v`
(`∂(x ⋆ v) = v - x`).
Catalogue: ht-con-antioriented-bicone. -/
theorem antiorientedBicone_point_d_one :
    ((antiorientedBicone (oriental 0)).complex.d 1 0).hom
        ((0, vertex, 0) : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) × (PUnit.{1} × ℤ)) =
        ((vertex, -1, 0) : (PUnit.{1} × ℤ) × ℤ × ℤ) ∧
      ((antiorientedBicone (oriental 0)).complex.d 1 0).hom
        ((0, 0, vertex) : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) × (PUnit.{1} × ℤ)) =
        (((0, -1), 0, 1) : (PUnit.{1} × ℤ) × ℤ × ℤ) :=
  ⟨rfl, rfl⟩

/-- The antioriented orientation of the 2-cells of `D¹◇̄`: `∂(u ⋆̄ e) = -e + u ⋆̄ ∂e` (from the
path `u → v₀ → v₁` to `u → v₁`) and `∂(e ⋆ v) = e + ∂e ⋆ v` (from `v₀ → v` to `v₀ → v₁ → v`).
Catalogue: ht-con-antioriented-bicone. -/
theorem antiorientedBicone_edge_d_two :
    ((antiorientedBicone (oriental 1)).complex.d 2 1).hom (0, edge, 0) =
        (-edge, (((0 : PUnit.{1}), (-1 : ℤ)), (1 : ℤ)), 0) ∧
      ((antiorientedBicone (oriental 1)).complex.d 2 1).hom (0, 0, edge) =
        (edge, 0, (((0 : PUnit.{1}), (-1 : ℤ)), (1 : ℤ))) :=
  ⟨rfl, rfl⟩

/-- The triangle through the cone commutes: `A → A ⋆ D⁰ → A◇̄` is the leg `A → A◇̄`.
Catalogue: ht-con-antioriented-bicone. -/
theorem toConeRight_comp_coneRightToAntiorientedBicone (A : AugmentedDirectedComplex) :
    A.toConeRight ≫ A.coneRightToAntiorientedBicone = A.toAntiorientedBicone :=
  Hom.ext (HomologicalComplex.hom_ext _ _ fun n => by
    rcases n with _ | k <;> exact AddCommGrpCat.ext fun _ => rfl)

/-- The triangle through the anticone commutes: `A → D⁰ ⋆̄ A → A◇̄` is the leg `A → A◇̄`.
Catalogue: ht-con-antioriented-bicone. -/
theorem toAnticoneLeft_comp_anticoneLeftToAntiorientedBicone (A : AugmentedDirectedComplex) :
    A.toAnticoneLeft ≫ A.anticoneLeftToAntiorientedBicone = A.toAntiorientedBicone :=
  Hom.ext (HomologicalComplex.hom_ext _ _ fun n => by
    rcases n with _ | k <;> exact AddCommGrpCat.ext fun _ => rfl)

/-- The co involution keeps the edges of the oriented bicone `D⁰◇`: `∂(u ⋆ x) = x - u`,
`∂(x ⋆ v) = v - x`.
Catalogue: ht-con-oriented-bicone-functor. -/
theorem orientedBicone_point_d_one :
    ((orientedBiconeFunctor.obj (oriental 0)).complex.d 1 0).hom
        ((0, vertex, 0) : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) × (PUnit.{1} × ℤ)) =
        ((vertex, -1, 0) : (PUnit.{1} × ℤ) × ℤ × ℤ) ∧
      ((orientedBiconeFunctor.obj (oriental 0)).complex.d 1 0).hom
        ((0, 0, vertex) : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) × (PUnit.{1} × ℤ)) =
        (((0, -1), 0, 1) : (PUnit.{1} × ℤ) × ℤ × ℤ) :=
  ⟨rfl, rfl⟩

/-- The oriented bicone `D¹◇` reverses the anticone 2-cell of `D¹◇̄`: `∂(u ⋆ e) = e - u ⋆ ∂e`.
Catalogue: ht-con-oriented-bicone-functor. -/
theorem orientedBicone_edge_d_two :
    ((orientedBiconeFunctor.obj (oriental 1)).complex.d 2 1).hom (0, edge, 0) =
      (edge, (((0 : PUnit.{1}), (1 : ℤ)), (-1 : ℤ)), 0) :=
  rfl

/-- The degenerate case `∅◇ = ∂D¹`: the two apexes have augmentation 1 and there is nothing in
positive degrees.
Catalogue: ht-con-oriented-bicone-functor. -/
theorem orientedBicone_empty :
    (orientedBiconeFunctor.obj empty).augmentation.hom ((0, 1, 0) : PUnit.{1} × ℤ × ℤ) = 1 ∧
      (orientedBiconeFunctor.obj empty).augmentation.hom ((0, 0, 1) : PUnit.{1} × ℤ × ℤ) = 1 ∧
      ∀ n, ∀ x y : (orientedBiconeFunctor.obj empty).complex.X (n + 1), x = y :=
  ⟨rfl, rfl, fun _ _ _ => Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _)
    (Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _) (Subsingleton.elim (α := PUnit.{1}) _ _))⟩

/-- The antioriented bislice of `∂D¹` (bipointed by the identity) has no objects: there is no
path `s → x → t` in `∂D¹`, so no bipointed map `D⁰◇̄ → ∂D¹`.
Catalogue: ht-con-antioriented-bislice. -/
theorem antiorientedBislice_boundary_isEmpty :
    IsEmpty ((antiorientedBislice.obj (Under.mk (𝟙 (antiorientedBiconeFunctor.obj empty)))).obj
      (Opposite.op (oriental 0))) := by
  refine ⟨fun (g : (bipointed antiorientedBiconeFunctor).obj (oriental 0) ⟶
    Under.mk (𝟙 (antiorientedBiconeFunctor.obj empty))) => ?_⟩
  let φ : (PUnit.{1} × ℤ) × ℤ × ℤ →+ PUnit.{1} × ℤ × ℤ := (g.right.hom.f 0).hom
  have hu : φ ((0, 0), 1, 0) = (0, 1, 0) :=
    congrArg (fun ψ => (ψ.hom.f 0).hom ((0, 1, 0) : PUnit.{1} × ℤ × ℤ)) (Under.w g)
  have hv : φ ((0, 0), 0, 1) = (0, 0, 1) :=
    congrArg (fun ψ => (ψ.hom.f 0).hom ((0, 0, 1) : PUnit.{1} × ℤ × ℤ)) (Under.w g)
  have hl : φ ((0, 1), -1, 0) = 0 := (congrArg (fun ψ => ψ.hom
    ((0, vertex, 0) : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) × (PUnit.{1} × ℤ)))
      (g.right.hom.comm 1 0)).symm
  have hr : φ ((0, -1), 0, 1) = 0 := (congrArg (fun ψ => ψ.hom
    ((0, 0, vertex) : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) × (PUnit.{1} × ℤ)))
      (g.right.hom.comm 1 0)).symm
  have h1 : φ ((0, 1), 0, 0) = φ ((0, 0), 1, 0) :=
    sub_eq_zero.1 ((map_sub φ ((0, 1), 0, 0) ((0, 0), 1, 0)).symm.trans hl)
  have h2 : φ ((0, 0), 0, 1) = φ ((0, 1), 0, 0) :=
    sub_eq_zero.1 ((map_sub φ ((0, 0), 0, 1) ((0, 1), 0, 0)).symm.trans hr)
  exact absurd (congrArg (fun p : PUnit.{1} × ℤ × ℤ => p.2.2)
    (hv.symm.trans (h2.trans (h1.trans hu)))) (by decide : ¬ ((1 : ℤ) = 0))

/-- The oriented bislice of `∂D¹` (bipointed by the identity) has no objects.
Catalogue: ht-con-oriented-bislice-functor. -/
theorem orientedBislice_boundary_isEmpty :
    IsEmpty ((orientedBislice.obj (Under.mk (𝟙 (orientedBiconeFunctor.obj empty)))).obj
      (Opposite.op (oriental 0))) := by
  refine ⟨fun (g : (bipointed orientedBiconeFunctor).obj (oriental 0) ⟶
    Under.mk (𝟙 (orientedBiconeFunctor.obj empty))) => ?_⟩
  let φ : (PUnit.{1} × ℤ) × ℤ × ℤ →+ PUnit.{1} × ℤ × ℤ := (g.right.hom.f 0).hom
  have hu : φ ((0, 0), 1, 0) = (0, 1, 0) :=
    congrArg (fun ψ => (ψ.hom.f 0).hom ((0, 1, 0) : PUnit.{1} × ℤ × ℤ)) (Under.w g)
  have hv : φ ((0, 0), 0, 1) = (0, 0, 1) :=
    congrArg (fun ψ => (ψ.hom.f 0).hom ((0, 0, 1) : PUnit.{1} × ℤ × ℤ)) (Under.w g)
  have hl : φ ((0, 1), -1, 0) = 0 := (congrArg (fun ψ => ψ.hom
    ((0, vertex, 0) : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) × (PUnit.{1} × ℤ)))
      (g.right.hom.comm 1 0)).symm
  have hr : φ ((0, -1), 0, 1) = 0 := (congrArg (fun ψ => ψ.hom
    ((0, 0, vertex) : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) × (PUnit.{1} × ℤ)))
      (g.right.hom.comm 1 0)).symm
  have h1 : φ ((0, 1), 0, 0) = φ ((0, 0), 1, 0) :=
    sub_eq_zero.1 ((map_sub φ ((0, 1), 0, 0) ((0, 0), 1, 0)).symm.trans hl)
  have h2 : φ ((0, 0), 0, 1) = φ ((0, 1), 0, 0) :=
    sub_eq_zero.1 ((map_sub φ ((0, 0), 0, 1) ((0, 1), 0, 0)).symm.trans hr)
  exact absurd (congrArg (fun p : PUnit.{1} × ℤ × ℤ => p.2.2)
    (hv.symm.trans (h2.trans (h1.trans hu)))) (by decide : ¬ ((1 : ℤ) = 0))

/-- The map from `∅` to `∅` is the identity. -/
theorem fromEmpty_empty : fromEmpty empty = 𝟙 empty :=
  Hom.ext (HomologicalComplex.hom_ext _ _ fun _ =>
    AddCommGrpCat.ext fun _ => Subsingleton.elim (α := PUnit.{1}) _ _)

/-- At `Y = ∅` a bislice has exactly one point, `X.hom` itself: `F ∅` is bipointed by its
identity. -/
theorem bislice_empty_unique (F : AugmentedDirectedComplex ⥤ AugmentedDirectedComplex)
    (X : Under (F.obj empty)) : Nonempty (Unique ((bipointed F).obj empty ⟶ X)) :=
  ⟨{ default := Under.homMk X.hom (by
        change F.map (fromEmpty empty) ≫ X.hom = X.hom
        rw [fromEmpty_empty, F.map_id, Category.id_comp])
     uniq := fun g => Under.UnderMorphism.ext (by
        have hg : F.map (fromEmpty empty) ≫ g.right = X.hom := Under.w g
        rw [fromEmpty_empty, F.map_id] at hg
        exact (Category.id_comp g.right).symm.trans hg) }⟩

/-- The degenerate case `Y = ∅`: the antioriented bislice of every bipointed `X` has exactly one
point, since `∅◇̄ = ∂D¹` is the source of the bipointing.
Catalogue: ht-con-antioriented-bislice. -/
theorem antiorientedBislice_empty (X : Under (antiorientedBiconeFunctor.obj empty)) :
    Nonempty (Unique ((antiorientedBislice.obj X).obj (Opposite.op empty))) :=
  bislice_empty_unique _ X

/-- The degenerate case `Y = ∅`: the oriented bislice of every bipointed `X` has exactly one
point, since `∅◇ = ∂D¹` is the source of the bipointing.
Catalogue: ht-con-oriented-bislice-functor. -/
theorem orientedBislice_empty (X : Under (orientedBiconeFunctor.obj empty)) :
    Nonempty (Unique ((orientedBislice.obj X).obj (Opposite.op empty))) :=
  bislice_empty_unique _ X

/-- The apexes `s ↦ u`, `t ↦ v` of `D¹◇̄`, as a map out of `∅◇ = ∂D¹`. -/
def apexMap : orientedBiconeFunctor.obj empty ⟶ (oriental 1).antiorientedBicone where
  hom :=
    { f := fun n => match n with
        | 0 => AddCommGrpCat.ofHom
            ((0 : PUnit.{1} →+ (oriental 1).complex.X 0).prodMap (AddMonoidHom.id (ℤ × ℤ)))
        | _ + 1 => AddCommGrpCat.ofHom 0
      comm' := by
        rintro i j (rfl : j + 1 = i)
        refine AddCommGrpCat.ext fun x => ?_
        have hx : x = 0 := Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _)
          (Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _)
            (Subsingleton.elim (α := PUnit.{1}) _ _))
        rw [hx, map_zero, map_zero] }
  comp_augmentation := AddCommGrpCat.ext fun _ => rfl
  map_submonoid
    | 0, _, hx => AddSubmonoid.mem_prod.2 ⟨zero_mem _, (AddSubmonoid.mem_prod.1 hx).2⟩
    | _ + 1, _, _ => zero_mem _

/-- `D¹◇̄` bipointed by its apexes, as an object under `∅◇`. -/
def arrowBicone : Under (orientedBiconeFunctor.obj empty) := Under.mk apexMap

/-- The oriented bislice differs from the antioriented one. At `Y = D¹`, the antioriented bislice
of `D¹◇̄` (bipointed by its apexes) has a point that is the identity on 1-cells. The oriented
bislice has none: the image of `u ⋆ e`, with `∂(u ⋆ e) = e + u ⋆ v₀ - u ⋆ v₁`, would need the
coefficient `-1` on the anticone `u ⋆̄ e`.
Catalogue: ht-con-oriented-bislice-functor. -/
theorem orientedBislice_arrow_ne :
    Nonempty {g : (antiorientedBislice.obj ((bipointed antiorientedBiconeFunctor).obj
        (oriental 1))).obj (Opposite.op (oriental 1)) //
      ∀ x, ((show (bipointed antiorientedBiconeFunctor).obj (oriental 1) ⟶ _ from
        g).right.hom.f 1).hom x = x} ∧
    IsEmpty {g : (orientedBislice.obj arrowBicone).obj (Opposite.op (oriental 1)) //
      ∀ x, ((show (bipointed orientedBiconeFunctor).obj (oriental 1) ⟶ arrowBicone from
        g).right.hom.f 1).hom x = x} := by
  refine ⟨⟨⟨(𝟙 ((bipointed antiorientedBiconeFunctor).obj (oriental 1)) :
    (bipointed antiorientedBiconeFunctor).obj (oriental 1) ⟶ _), fun _ => rfl⟩⟩,
    ⟨fun ⟨g, hg⟩ => ?_⟩⟩
  change (bipointed orientedBiconeFunctor).obj (oriental 1) ⟶ arrowBicone at g
  replace hg : ∀ x, (g.right.hom.f 1).hom x = x := hg
  let c : ((bipointed orientedBiconeFunctor).obj (oriental 1)).right.complex.X 2 :=
    show (oriental 1).complex.X 2 × (oriental 1).complex.X 1 × (oriental 1).complex.X 1 from
      (0, edge, 0)
  have hc : c ∈ ((bipointed orientedBiconeFunctor).obj (oriental 1)).right.submonoid 2 :=
    AddSubmonoid.mem_prod.2 ⟨zero_mem _, AddSubmonoid.mem_prod.2 ⟨AddSubmonoid.mem_prod.2
      ⟨zero_mem _, show (0 : PUnit.{1}) ∈ empty.submonoid 0 ∧ (0 : ℤ) ≤ 1 from
        ⟨zero_mem _, zero_le_one⟩⟩, zero_mem _⟩⟩
  have hC := g.right.map_submonoid 2 c hc
  have hd : (arrowBicone.right.complex.d 2 1).hom ((g.right.hom.f 2).hom c) =
      (g.right.hom.f 1).hom
        ((((bipointed orientedBiconeFunctor).obj (oriental 1)).right.complex.d 2 1).hom c) :=
    congrArg (fun φ => φ.hom c) (g.right.hom.comm 2 1)
  replace hd := hd.trans (hg _)
  generalize (g.right.hom.f 2).hom c = C at hC hd
  obtain ⟨a, ⟨l1, ⟨l2, p⟩⟩, r⟩ := C
  have hp : 0 ≤ p :=
    ((AddSubmonoid.mem_prod.1 (AddSubmonoid.mem_prod.1 (AddSubmonoid.mem_prod.1 hC).2).1).2).2
  have h2 : empty.augmentation.hom l2 + p = -1 := congrArg
    (fun z => (show (oriental 1).complex.X 1 × (oriental 1).complex.X 0 ×
      (oriental 1).complex.X 0 from z).2.1.2) hd
  have h0 : empty.augmentation.hom l2 = 0 := rfl
  rw [h0, zero_add] at h2
  have h3 : p = -1 := h2
  omega

/-- The degenerate case `∂◇̄⁰ = ∅`: every group is trivial.
Catalogue: ht-not-boundary-of-the-antioriented-orthoplex. -/
theorem orthoplexBoundary_zero : ∀ k, ∀ x y : (orthoplexBoundary 0).complex.X k, x = y :=
  fun _ x y => Subsingleton.elim (α := PUnit.{1}) x y

/-- `∂◇̄² = (∂D¹)◇̄` is the boundary of a square: the anticone edge over `s` runs `u → s`, the cone
edge over `t` runs `t → v`.
Catalogue: ht-not-boundary-of-the-antioriented-orthoplex. -/
theorem orthoplexBoundary_two_d_one :
    ((orthoplexBoundary 2).complex.d 1 0).hom (0, ((0 : PUnit.{1}), (1 : ℤ), (0 : ℤ)), 0) =
        (((0 : PUnit.{1}), (1 : ℤ), (0 : ℤ)), -1, 0) ∧
      ((orthoplexBoundary 2).complex.d 1 0).hom (0, 0, ((0 : PUnit.{1}), (0 : ℤ), (1 : ℤ))) =
        (((0 : PUnit.{1}), (0 : ℤ), (-1 : ℤ)), 0, 1) :=
  ⟨rfl, rfl⟩

/-- `α_1 : ∂D¹ → ∂◇̄¹` is the evident isomorphism: `⊥ ↦ s`, `⊤ ↦ t`.
Catalogue: ht-con-attaching-maps-for-the-antioriented-orthoplexes. -/
theorem orthoplexAttachingMap_one :
    ((orthoplexAttachingMap 1).hom.f 0).hom ((1 : ℤ), (0 : ℤ)) =
        ((0 : PUnit.{1}), (1 : ℤ), (0 : ℤ)) ∧
      ((orthoplexAttachingMap 1).hom.f 0).hom ((0 : ℤ), (1 : ℤ)) =
        ((0 : PUnit.{1}), (0 : ℤ), (1 : ℤ)) :=
  ⟨rfl, rfl⟩

/-- `α_2` sends the 1-cell `S(⊥)` of `∂D²` to the path `u → s → v` of the square `∂◇̄²`.
Catalogue: ht-con-attaching-maps-for-the-antioriented-orthoplexes. -/
theorem orthoplexAttachingMap_two :
    ((orthoplexAttachingMap 2).hom.f 1).hom ((1 : ℤ), (0 : ℤ)) =
      (0, ((0 : PUnit.{1}), (1 : ℤ), (0 : ℤ)), ((0 : PUnit.{1}), (1 : ℤ), (0 : ℤ))) :=
  rfl

/-- The degenerate case `◇̄⁰ = D⁰`, the point: the augmentation is a bijection `ℤ ≅ ℤ` on the one
vertex and there is nothing in positive degrees.
Catalogue: ht-con-antioriented-orthoplex. -/
theorem antiorientedOrthoplex_zero :
    Function.Bijective (antiorientedOrthoplex 0).augmentation.hom ∧
      ∀ n, ∀ x y : (antiorientedOrthoplex 0).complex.X (n + 1), x = y := by
  have key : ∀ x : PUnit.{1} × ℤ, (antiorientedOrthoplex 0).augmentation.hom x = x.2 :=
    fun x => show (0 : ℤ) + x.2 = x.2 from zero_add x.2
  refine ⟨⟨fun a b h => Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _)
    ((key a).symm.trans (h.trans (key b))), fun k => ⟨((0 : PUnit.{1}), k), key (0, k)⟩⟩,
    fun _ _ _ => Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _)
      (Subsingleton.elim (α := PUnit.{1}) _ _)⟩

/-- `◇̄¹ = D¹`: the attached edge runs `s → t`, `∂e = t - s`.
Catalogue: ht-con-antioriented-orthoplex. -/
theorem antiorientedOrthoplex_one_d_one :
    ((antiorientedOrthoplex 1).complex.d 1 0).hom (0, fun _ => 1) =
      (((0 : PUnit.{1}), (-1 : ℤ), (1 : ℤ)), 0) :=
  rfl

/-- The 2-cell of `◇̄²` runs from the path through `s` to the path through `t`.
Catalogue: ht-con-antioriented-orthoplex. -/
theorem antiorientedOrthoplex_two_d_two :
    ((antiorientedOrthoplex 2).complex.d 2 1).hom (0, fun _ => 1) =
      ((0, ((0 : PUnit.{1}), (-1 : ℤ), (1 : ℤ)), ((0 : PUnit.{1}), (-1 : ℤ), (1 : ℤ))), 0) :=
  rfl

/-- The degenerate case `◇⁰ = (D⁰)^co`, the point: the augmentation is a bijection `ℤ ≅ ℤ` on the
one vertex and there is nothing in positive degrees.
Catalogue: ht-con-oriented-orthoplex-via-the-co-involution. -/
theorem orientedOrthoplex_zero :
    Function.Bijective (orientedOrthoplex 0).augmentation.hom ∧
      ∀ n, ∀ x y : (orientedOrthoplex 0).complex.X (n + 1), x = y := by
  have key : ∀ x : PUnit.{1} × ℤ, (orientedOrthoplex 0).augmentation.hom x = x.2 :=
    fun x => show (0 : ℤ) + x.2 = x.2 from zero_add x.2
  refine ⟨⟨fun a b h => Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _)
    ((key a).symm.trans (h.trans (key b))), fun k => ⟨((0 : PUnit.{1}), k), key (0, k)⟩⟩,
    fun _ _ _ => Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _)
      (Subsingleton.elim (α := PUnit.{1}) _ _)⟩

/-- `◇¹ = (◇̄¹)^co` keeps the edge `s → t`.
Catalogue: ht-con-oriented-orthoplex-via-the-co-involution. -/
theorem orientedOrthoplex_one_d_one :
    ((orientedOrthoplex 1).complex.d 1 0).hom (0, fun _ => 1) =
      (((0 : PUnit.{1}), (-1 : ℤ), (1 : ℤ)), 0) :=
  rfl

/-- The 2-cell of `◇² = (◇̄²)^co` is reversed: it runs from the path through `t` to the path
through `s`.
Catalogue: ht-con-oriented-orthoplex-via-the-co-involution. -/
theorem orientedOrthoplex_two_d_two :
    ((orientedOrthoplex 2).complex.d 2 1).hom (0, fun _ => 1) =
      ((0, ((0 : PUnit.{1}), (1 : ℤ), (-1 : ℤ)), ((0 : PUnit.{1}), (1 : ℤ), (-1 : ℤ))), 0) :=
  rfl

end AugmentedDirectedComplex.OrthoplexSanity
