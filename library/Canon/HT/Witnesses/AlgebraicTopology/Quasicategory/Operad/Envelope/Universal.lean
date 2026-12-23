import Canon.AlgebraicTopology.Quasicategory.Operad.Envelope.Universal
import Canon.AlgebraicTopology.Quasicategory.Operad.Envelope.Universal.Sanity

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Envelope.Universal

/-- `collapseLeft m n : ⟨m + n⟩ → ⟨m⟩` is natural: a transformation `⊕ ⟶ pr₁`. -/
def collapseLeftNat : FinPointed.concat ⟶ CategoryTheory.Prod.fst FinPointed FinPointed where
  app q := FinPointed.collapseLeft q.1 q.2
  naturality q r f := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    have h₁ : f.1.hom.toFun none = none := f.1.hom.map_point
    rcases o with _ | i
    · exact h₁.symm
    · refine Fin.addCases (m := q.1) (n := q.2) (fun i => ?_) (fun j => ?_) i
      · rcases hf : f.1.hom.toFun (some i) with _ | k <;>
          simp [FinPointed.concat, FinPointed.collapseLeft, FinPointed.ofPartial, hf]
      · rcases hf : f.2.hom.toFun (some j) with _ | k <;>
          simp [FinPointed.concat, FinPointed.collapseLeft, FinPointed.ofPartial, hf, h₁]))

/-- `collapseRight m n : ⟨m + n⟩ → ⟨n⟩` is natural: a transformation `⊕ ⟶ pr₂`. -/
def collapseRightNat : FinPointed.concat ⟶ CategoryTheory.Prod.snd FinPointed FinPointed where
  app q := FinPointed.collapseRight q.1 q.2
  naturality q r f := InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    have h₂ : f.2.hom.toFun none = none := f.2.hom.map_point
    rcases o with _ | i
    · exact h₂.symm
    · refine Fin.addCases (m := q.1) (n := q.2) (fun i => ?_) (fun j => ?_) i
      · rcases hf : f.1.hom.toFun (some i) with _ | k <;>
          simp [FinPointed.concat, FinPointed.collapseRight, FinPointed.ofPartial, hf, h₂]
      · rcases hf : f.2.hom.toFun (some j) with _ | k <;>
          simp [FinPointed.concat, FinPointed.collapseRight, FinPointed.ofPartial, hf]))

/-- The nerve of a functor `[1] × (Fin∗ × Fin∗) ⥤ Fin∗`, as a map `(N(Fin∗) × N(Fin∗)) × Δ¹ →
N(Fin∗)`. -/
def nerveHtpy (H : Fin 2 × (FinPointed × FinPointed) ⥤ FinPointed) :
    (finPointedNerve.{u} ⊗ finPointedNerve.{u}) ⊗ Δ[1] ⟶ finPointedNerve.{u} where
  app _ := ↾fun x ↦ ULift.up
    ((SimplexCategory.toCat.map x.2.down).toFunctor.prod' (x.1.1.down.prod' x.1.2.down) ⋙ H)
  naturality _ _ _ := rfl

/-- A simplex all of whose edges satisfy `R` lies in `largestWith X 1 R`. -/
theorem mem_largestWith {X : SSet.{u}} {R : X _⦋1⦌ → Prop} {k : ℕ} {s : X _⦋k⦌}
    (h : ∀ g : ⦋1⦌ ⟶ ⦋k⦌, R (X.map g.op s)) :
    s ∈ (Subcomplex.largestWith X 1 R).obj (op ⦋k⦌) := by
  let A : X.Subcomplex :=
    { obj := fun U => {t | ∀ g : ⦋1⦌ ⟶ U.unop, R (X.map g.op t)}
      map := fun {U V} f t ht g => by
        have := ht (g ≫ f.unop)
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this }
  have hA : A ∈ Set.ofPred fun B : X.Subcomplex => ∀ t ∈ B.obj (op ⦋1⦌), R t := fun t ht => by
    simpa using ht (𝟙 _)
  exact (le_sSup hA : A ≤ Subcomplex.largestWith X 1 R) (op ⦋k⦌) h

/-- Every edge of a simplex of `O^act` is active. -/
theorem isActiveOver_of_mem {X : SSet.{u}} {p : X ⟶ finPointedNerve.{u}} {k : ℕ}
    {s : X _⦋k⦌} (hs : s ∈ (activeSubcategory p).obj (op ⦋k⦌)) (g : ⦋1⦌ ⟶ ⦋k⦌) :
    IsActiveOver p (X.map g.op s) := by
  have h := (activeSubcategory p).map g.op hs
  obtain ⟨_, ⟨B, hB, rfl⟩, hm⟩ := Set.mem_sUnion.1 h
  exact hB _ hm

/-- The active subcategory of the commutative ∞-operad `𝟙 : N(Fin∗) → N(Fin∗)`. -/
abbrev actComm : finPointedNerve.{u}.Subcomplex := activeSubcategory (𝟙 finPointedNerve.{u})

/-- `⊕` carries pairs of active simplices to active simplices. -/
theorem concat_mem {k : ℕ} (z : ((actComm.{u} : SSet.{u}) ⊗ (actComm.{u} : SSet.{u})) _⦋k⦌) :
    (finPointedConcat.{u}.app _ (z.1.1, z.2.1)) ∈ actComm.{u}.obj (op ⦋k⦌) :=
  mem_largestWith fun g => by
    have h₁ := isActiveOver_of_mem z.1.2 g
    have h₂ := isActiveOver_of_mem z.2.2 g
    exact EnvelopeUniversalSanity.isActive_concat_map (q := (_, _)) (r := (_, _))
      (((finPointedNerve.{u}.map g.op z.1.1).down.hom,
        (finPointedNerve.{u}.map g.op z.2.1).down.hom)) h₁ h₂

/-- `⊕ : Comm^⊗_act × Comm^⊗_act → Comm^⊗_act`. -/
def commConcat : (actComm.{u} : SSet.{u}) ⊗ (actComm.{u} : SSet.{u}) ⟶ actComm.{u} :=
  Subcomplex.lift ((actComm.ι ⊗ₘ actComm.ι) ≫ finPointedConcat) (by
    rintro ⟨k⟩ _ ⟨z, rfl⟩
    induction k using SimplexCategory.rec with | _ k => exact concat_mem z)

/-- On a constant `[1]`-coordinate `a`, the functor `(K, L) ↦ H(a)(L)` is `L ⋙ H(a)`. -/
theorem prod'_uncurry_of_obj_eq {J D E : Type*} [Category J] [Category D] [Category E]
    {F₀ F₁ : D ⥤ E} (α : F₀ ⟶ F₁) (K : J ⥤ Fin 2) (L : J ⥤ D) (a : Fin 2)
    (hK : ∀ j, K.obj j = a) :
    K.prod' L ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ α) =
      L ⋙ (ComposableArrows.mk₁ α).obj a := by
  obtain rfl : K = (Functor.const J).obj a :=
    CategoryTheory.Functor.ext hK fun _ _ _ => Subsingleton.elim _ _
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  fin_cases a <;> simp <;> exact Category.id_comp _

/-- `X ⊕ Y → X`: the nerve of `⊕ ⟶ pr₁` (components `collapseLeft`) on `Comm^⊗_act`. -/
def commProjLeft : ((actComm.{u} : SSet.{u}) ⊗ (actComm.{u} : SSet.{u})) ⊗ Δ[1] ⟶
    finPointedNerve.{u} :=
  ((actComm.ι ⊗ₘ actComm.ι) ▷ Δ[1]) ≫
    nerveHtpy (Functor.uncurry.obj (ComposableArrows.mk₁ collapseLeftNat))

/-- The source of `X ⊕ Y → X` is `X ⊕ Y`. -/
theorem commProjLeft_zero : ι₀ ≫ commProjLeft.{u} = commConcat ≫ actComm.ι := by
  ext ⟨k⟩ z
  induction k using SimplexCategory.rec with | _ k =>
  exact congrArg ULift.up (prod'_uncurry_of_obj_eq _ _ _ 0 fun _ => rfl)

/-- The target of `X ⊕ Y → X` is `X`. -/
theorem commProjLeft_one : ι₁ ≫ commProjLeft.{u} = fst _ _ ≫ actComm.ι := by
  ext ⟨k⟩ z
  induction k using SimplexCategory.rec with | _ k =>
  exact congrArg ULift.up (prod'_uncurry_of_obj_eq _ _ _ 1 fun _ => rfl)

/-- `X ⊕ Y → Y`: the nerve of `⊕ ⟶ pr₂` (components `collapseRight`) on `Comm^⊗_act`. -/
def commProjRight : ((actComm.{u} : SSet.{u}) ⊗ (actComm.{u} : SSet.{u})) ⊗ Δ[1] ⟶
    finPointedNerve.{u} :=
  ((actComm.ι ⊗ₘ actComm.ι) ▷ Δ[1]) ≫
    nerveHtpy (Functor.uncurry.obj (ComposableArrows.mk₁ collapseRightNat))

/-- The source of `X ⊕ Y → Y` is `X ⊕ Y`. -/
theorem commProjRight_zero : ι₀ ≫ commProjRight.{u} = commConcat ≫ actComm.ι := by
  ext ⟨k⟩ z
  induction k using SimplexCategory.rec with | _ k =>
  exact congrArg ULift.up (prod'_uncurry_of_obj_eq _ _ _ 0 fun _ => rfl)

/-- The target of `X ⊕ Y → Y` is `Y`. -/
theorem commProjRight_one : ι₁ ≫ commProjRight.{u} = snd _ _ ≫ actComm.ι := by
  ext ⟨k⟩ z
  induction k using SimplexCategory.rec with | _ k =>
  exact congrArg ULift.up (prod'_uncurry_of_obj_eq _ _ _ 1 fun _ => rfl)

/-- The edge `0 → 1` of `(id, L) ⋙ H` is `α_{L 0} ≫ H(1)(L(0 → 1))`. -/
theorem uncurry_map_01 {D E : Type*} [Category D] [Category E] {F₀ F₁ : D ⥤ E}
    (α : F₀ ⟶ F₁) (L : Fin 2 ⥤ D) (h : (0 : Fin 2) ⟶ 1) :
    ((𝟭 _).prod' L ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ α)).map h =
      α.app (L.obj 0) ≫ F₁.map (L.map h) := rfl

/-- The component of `X ⊕ Y → X` at `(X, Y)` over `⟨m⟩, ⟨n⟩` is `collapseLeft m n`. -/
theorem commProjLeft_component (x y : (actComm.{u} : SSet.{u}) _⦋0⦌) :
    natTransComponent commProjLeft.{u} (x, y) =
      finStarEdge (FinPointed.collapseLeft (x.1.down.obj 0) (y.1.down.obj 0)) := by
  refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
  dsimp only [ComposableArrows.hom, ComposableArrows.map']
  refine (uncurry_map_01 collapseLeftNat _ (homOfLE (by decide))).trans ?_
  refine ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (CategoryTheory.Functor.map x.1.down) (Subsingleton.elim _ (𝟙 _))).trans
    (x.1.down.map_id _)

/-- Every edge is coCartesian for the identity. -/
theorem isCocartesianEdge_id {D : SSet.{u}} (e : D _⦋1⦌) : IsCocartesianEdge (𝟙 D) e :=
  fun _ σ τ _ sq => ⟨⟨⟨τ, sq.w.symm.trans (Category.comp_id σ), Category.comp_id τ⟩⟩⟩

/-- `⟨m + n⟩ → ⟨m⟩`, forgetting the last `n` points, is inert. -/
theorem inert_collapseLeft (m n : ℕ) : FinPointed.inert (FinPointed.collapseLeft m n) := by
  intro j
  refine ⟨some (Fin.castAdd n j), by simp [FinPointed.collapseLeft, FinPointed.ofPartial], ?_⟩
  rintro (_ | i) h
  · simp [FinPointed.collapseLeft, FinPointed.ofPartial] at h
  · revert h
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [FinPointed.collapseLeft, FinPointed.ofPartial]

/-- `⟨m + n⟩ → ⟨n⟩`, forgetting the first `m` points, is inert. -/
theorem inert_collapseRight (m n : ℕ) : FinPointed.inert (FinPointed.collapseRight m n) := by
  intro j
  refine ⟨some (Fin.natAdd m j), by simp [FinPointed.collapseRight, FinPointed.ofPartial], ?_⟩
  rintro (_ | i) h
  · simp [FinPointed.collapseRight, FinPointed.ofPartial] at h
  · revert h
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [FinPointed.collapseRight, FinPointed.ofPartial]

/-- The component of `X ⊕ Y → Y` at `(X, Y)` over `⟨m⟩, ⟨n⟩` is `collapseRight m n`. -/
theorem commProjRight_component (x y : (actComm.{u} : SSet.{u}) _⦋0⦌) :
    natTransComponent commProjRight.{u} (x, y) =
      finStarEdge (FinPointed.collapseRight (x.1.down.obj 0) (y.1.down.obj 0)) := by
  refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
  dsimp only [ComposableArrows.hom, ComposableArrows.map']
  refine (uncurry_map_01 collapseRightNat _ (homOfLE (by decide))).trans ?_
  refine ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (CategoryTheory.Functor.map y.1.down) (Subsingleton.elim _ (𝟙 _))).trans
    (y.1.down.map_id _)

/-- A vertex of `N(Fin∗)` is the vertex `⟨m⟩` of its object. -/
theorem vertex_eq (x : (actComm.{u} : SSet.{u}) _⦋0⦌) :
    actComm.{u}.ι.app _ x = finStarVertex (x.1.down.obj 0) :=
  congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- The concatenation functor of the commutative ∞-operad `Comm^⊗ = N(Fin∗)`, `p = 𝟙` (Lurie,
Higher Algebra, Example 2.1.1.18): `⟨m⟩ ⊕ ⟨n⟩ = ⟨m + n⟩` on active simplices, with the inert
transformations `X ⊕ Y → X`, `X ⊕ Y → Y` over `collapseLeft m n`, `collapseRight m n`.
See more: Lurie, Higher Algebra, Remark 2.2.4.6 (pdf p. 212).
Catalogue: ht-con-concatenation-functor-on-the-active-morphism-subcategory. -/
def commConcatenationFunctor : ConcatenationFunctor (𝟙 finPointedNerve.{u}) where
  toFun := commConcat
  over := by simp [commConcat]
  projLeft := commProjLeft
  projLeft_zero := commProjLeft_zero
  projLeft_one := commProjLeft_one
  projLeft_inert x y := by
    refine ⟨⟨?_, isCocartesianEdge_id _⟩, _, _, vertex_eq x, vertex_eq y,
      commProjLeft_component x y⟩
    show FinPointed.inert (natTransComponent commProjLeft (x, y)).down.hom
    rw [commProjLeft_component]
    exact inert_collapseLeft _ _
  projRight := commProjRight
  projRight_zero := commProjRight_zero
  projRight_one := commProjRight_one
  projRight_inert x y := by
    refine ⟨⟨?_, isCocartesianEdge_id _⟩, _, _, vertex_eq x, vertex_eq y,
      commProjRight_component x y⟩
    show FinPointed.inert (natTransComponent commProjRight (x, y)).down.hom
    rw [commProjRight_component]
    exact inert_collapseRight _ _

end HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Envelope.Universal
