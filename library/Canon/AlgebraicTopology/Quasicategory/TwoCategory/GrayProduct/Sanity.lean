import Canon.AlgebraicTopology.Quasicategory.TwoCategory.GrayProduct

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed

namespace GrayProductSanity

/-- The simplicial space `[k] ↦ Bool^{[k]}` (maps on vertices, product topology). -/
def boolVertices : SimplicialObject TopCat.{0} where
  obj n := TopCat.of (Fin (n.unop.len + 1) → Bool)
  map θ := TopCat.ofHom ⟨fun g => g ∘ θ.unop.toOrderHom, continuous_pi fun _ => continuous_apply _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The bisimplicial space `(m, n) ↦ Bool^{[m]}`, constant in the inner index. -/
abbrev boolRows : BisimplicialSpace.{0} := boolVertices ⋙ Functor.const _

/-- `FinPointed.fold 0 : ⟨0⟩ → ⟨1⟩` is active. -/
theorem isActive_fold_zero : FinPointed.IsActive (FinPointed.fold 0) := by
  rintro (_ | ⟨⟨_, h⟩⟩) _
  · rfl
  · exact absurd h (Nat.not_lt_zero _)

/-- There is no active map `⟨1⟩ → ⟨0⟩`. -/
theorem not_isActive_one_zero (f : Arrow FinPointed) (hf : FinPointed.IsActive f.hom)
    (h₁ : f.left = FinPointed.of 1) (h₂ : f.right = FinPointed.of 0) : False := by
  obtain ⟨l, r, g⟩ := f
  change l = FinPointed.of 1 at h₁
  change r = FinPointed.of 0 at h₂
  subst h₁ h₂
  have key := hf (some (0 : Fin 1))
  cases hg : g.hom.toFun (some (0 : Fin 1)) with
  | none => exact Option.some_ne_none _ (key hg)
  | some j => exact j.elim0

/-- `(X^reflect)_{1,0} = X_{0,1}`; for `X_{m,n} = Bool^{[m]}` it has `2` points. -/
theorem card_reflect_boolRows_one_zero :
    Nat.card (((BisimplicialSpace.reflect boolRows).obj (op ⦋1⦌)).obj (op ⦋0⦌)) = 2 := by
  show Nat.card (Fin 1 → Bool) = 2
  simp [Nat.card_eq_fintype_card]

/-- `(X^reflect)_{0,1} = X_{1,0}`; for `X_{m,n} = Bool^{[m]}` it has `4` points. -/
theorem card_reflect_boolRows_zero_one :
    Nat.card (((BisimplicialSpace.reflect boolRows).obj (op ⦋0⦌)).obj (op ⦋1⦌)) = 4 := by
  show Nat.card (Fin 2 → Bool) = 4
  simp [Nat.card_eq_fintype_card]

/-- The `0`-simplices of `largestWith X 0 R` satisfy `R`. -/
theorem of_mem_largestWith {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {s : X _⦋0⦌}
    (h : s ∈ (SSet.Subcomplex.largestWith X 0 R).obj (op ⦋0⦌)) : R s := by
  rw [SSet.Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at h
  obtain ⟨_, ⟨A, hA, rfl⟩, hs⟩ := h
  exact hA s hs

/-- A vertex satisfying `R` lies in `largestWith X 0 R`. -/
theorem mem_largestWith {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {s : X _⦋0⦌} (h : R s) :
    s ∈ (SSet.Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  let A : X.Subcomplex :=
    { obj := fun U => {t | ∀ g : ⦋0⦌ ⟶ U.unop, R (X.map g.op t)}
      map := fun {U V} f t ht g => by
        have := ht (g ≫ f.unop)
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at this }
  have hA : A ∈ Set.ofPred fun B : X.Subcomplex => ∀ t ∈ B.obj (op ⦋0⦌), R t := fun t ht => by
    simpa using ht (𝟙 _)
  refine (le_sSup hA : A ≤ SSet.Subcomplex.largestWith X 0 R) (op ⦋0⦌) fun g => ?_
  rw [Subsingleton.elim g (𝟙 _)]
  simpa using h

/-- The vertex of `Fun(Δ¹, X)` named by an edge of `X`. -/
noncomputable def arrowVertex {X : SSet.{u}} (e : X _⦋1⦌) : ((ihom Δ[1]).obj X) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ SSet.yonedaEquiv.symm e))

/-- `edgeOfArrowVertex` recovers the edge named by `arrowVertex`. -/
theorem edgeOfArrowVertex_arrowVertex {X : SSet.{u}} (e : X _⦋1⦌) :
    SSet.edgeOfArrowVertex (arrowVertex e) = e := by
  simp [SSet.edgeOfArrowVertex, arrowVertex, uncurry_curry]

/-- A constant map takes the value `y` at every vertex. -/
theorem const_app_vertex {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) x = y := by
  have key : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Y.map f.op y = y := fun f ↦ by
    rw [Subsingleton.elim f (𝟙 _)]; simp
  exact key _

/-- Evaluating a vertex `F` of `Fun(K, D)` at `k` is applying `homOfVertex F` to `k`. -/
theorem evalAt_app_vertex {K D : SSet.{u}} (F : ((ihom K).obj D) _⦋0⦌) (k : K _⦋0⦌) :
    (SSet.evalAt D k).app (op ⦋0⦌) F = (SSet.homOfVertex F).app (op ⦋0⦌) k := by
  have h : SSet.homOfVertex F = lift (𝟙 K) (SSet.const F) ≫ (ihom.ev K).app D := by
    rw [SSet.homOfVertex, uncurry_eq, lift_whiskerLeft_assoc]
    congr 2
  rw [h]
  change ((ihom.ev K).app D).app _ ((SSet.const k).app _ F, F) =
    ((ihom.ev K).app D).app _ (k, (SSet.const F).app _ k)
  rw [const_app_vertex, const_app_vertex]

/-- Evaluating a vertex of `Fun(Δ¹, X)` at `i` is the `i`-th endpoint of its edge. -/
theorem evalAt_eq_δ {X : SSet.{u}} (w : ((ihom Δ[1]).obj X) _⦋0⦌) (i : Fin 2) :
    (SSet.evalAt (K := Δ[1]) X (SSet.stdSimplex.obj₀Equiv.symm i)).app _ w =
      X.δ i.rev (SSet.edgeOfArrowVertex w) := by
  have h1 : Δ[1].δ i.rev (SSet.yonedaEquiv (𝟙 Δ[1])) = SSet.stdSimplex.obj₀Equiv.symm i := by
    apply SSet.stdSimplex.ext; intro j; fin_cases j; fin_cases i <;> rfl
  have h2 : SSet.edgeOfArrowVertex w = (SSet.homOfVertex w).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]; rfl
  rw [evalAt_app_vertex, h2, SimplicialObject.δ, ← NatTrans.naturality_apply, ← h1]
  rfl

/-- The edge `fold 0 : ⟨0⟩ → ⟨1⟩` as an object of `Act(N(Fin∗))`. -/
noncomputable def foldZeroArrow :
    (SSet.activeArrowCategory (𝟙 SSet.finPointedNerve.{u}) : SSet.{u}) _⦋0⦌ :=
  ⟨arrowVertex (SSet.finStarEdge (FinPointed.fold 0)), mem_largestWith (by
    rw [edgeOfArrowVertex_arrowVertex]
    exact isActive_fold_zero)⟩

/-- Test (`RLax(∗) = fSet ∋ ∅`): `RLax(∗)` has an object over `⟨1⟩` whose `O^⊗`-component is
`⟨0⟩`: the empty finite set, via the active map `⟨0⟩ → ⟨1⟩`. -/
theorem exists_rightLaxEnvelope_pt_empty :
    ∃ v : (SSet.rightLaxEnvelope (𝟙 SSet.finPointedNerve.{0})) _⦋0⦌,
      ((SSet.rightLaxEnvelope.proj _).app _ v).down.obj 0 = FinPointed.of 1 ∧
      ((pullback.fst _ _ : SSet.rightLaxEnvelope _ ⟶ _).app _ v).down.obj 0 =
        FinPointed.of 0 := by
  have hw : ((SSet.activeArrowCategory (𝟙 SSet.finPointedNerve.{0})).ι ≫
      SSet.evalAt (K := Δ[1]) _ (SSet.stdSimplex.obj₀Equiv.symm 0)).app _ foldZeroArrow =
      SSet.finStarVertex 0 := by
    change (SSet.evalAt (K := Δ[1]) _ (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
      (arrowVertex (SSet.finStarEdge (FinPointed.fold 0))) = _
    rw [evalAt_eq_δ, edgeOfArrowVertex_arrowVertex]
    exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
  let f : Δ[0] ⟶ SSet.rightLaxEnvelope (𝟙 SSet.finPointedNerve.{0}) :=
    pullback.lift (SSet.yonedaEquiv.symm (SSet.finStarVertex 0))
      (SSet.yonedaEquiv.symm foldZeroArrow) (SSet.yonedaEquiv.injective (by
        rw [Category.comp_id, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, hw]))
  refine ⟨SSet.yonedaEquiv f, ?_, ?_⟩
  · have hf : f ≫ SSet.rightLaxEnvelope.proj _ = SSet.yonedaEquiv.symm foldZeroArrow ≫
        (SSet.activeArrowCategory (𝟙 SSet.finPointedNerve.{0})).ι ≫
          SSet.evalAt (K := Δ[1]) _ (SSet.stdSimplex.obj₀Equiv.symm 1) := by
      simp only [f, SSet.rightLaxEnvelope.proj, SSet.operadicEnvelope.proj,
        SSet.operadicEnvelope.arrow, Category.assoc, pullback.lift_snd_assoc]
    rw [← SSet.yonedaEquiv_comp, hf, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change ((SSet.evalAt (K := Δ[1]) SSet.finPointedNerve.{0}
      (SSet.stdSimplex.obj₀Equiv.symm 1)).app _
      (arrowVertex (SSet.finStarEdge.{0} (FinPointed.fold 0)))).down.obj 0 = _
    rw [evalAt_eq_δ, edgeOfArrowVertex_arrowVertex]
    rfl
  · rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    rfl

/-- Non-instance: `RLax(∗)` has no object over `⟨0⟩` with `O^⊗`-component `⟨1⟩` (no active map
`⟨1⟩ → ⟨0⟩`; under all arrows, or inert ones, the collapse `⟨1⟩ → ⟨0⟩` would be one). -/
theorem not_exists_rightLaxEnvelope_pt_one_zero :
    ¬ ∃ v : (SSet.rightLaxEnvelope (𝟙 SSet.finPointedNerve.{0})) _⦋0⦌,
      ((pullback.fst _ _ : SSet.rightLaxEnvelope _ ⟶ _).app _ v).down.obj 0 = FinPointed.of 1 ∧
      ((SSet.rightLaxEnvelope.proj _).app _ v).down.obj 0 = FinPointed.of 0 := by
  rintro ⟨v, h₁, h₂⟩
  let w := (pullback.snd _ _ : SSet.rightLaxEnvelope (𝟙 SSet.finPointedNerve.{0}) ⟶ _).app _ v
  have hact : SSet.IsActiveOver (𝟙 SSet.finPointedNerve.{0}) (SSet.edgeOfArrowVertex w.1) :=
    of_mem_largestWith (R := fun w => SSet.IsActiveOver _ (SSet.edgeOfArrowVertex w)) w.2
  have hc := congrArg (fun φ => φ.app _ v) (pullback.condition (f := 𝟙 SSet.finPointedNerve.{0})
    (g := (SSet.activeArrowCategory (𝟙 SSet.finPointedNerve.{0})).ι ≫
      SSet.evalAt (K := Δ[1]) _ (SSet.stdSimplex.obj₀Equiv.symm 0)))
  change (pullback.fst _ _ : SSet.rightLaxEnvelope _ ⟶ _).app _ v =
    (SSet.evalAt (K := Δ[1]) _ (SSet.stdSimplex.obj₀Equiv.symm 0)).app _ w.1 at hc
  rw [evalAt_eq_δ] at hc
  have hp : (SSet.rightLaxEnvelope.proj _).app _ v =
      (SSet.evalAt (K := Δ[1]) _ (SSet.stdSimplex.obj₀Equiv.symm 1)).app _ w.1 := rfl
  rw [evalAt_eq_δ] at hp
  rw [hc] at h₁
  rw [hp] at h₂
  exact not_isActive_one_zero (Arrow.mk (SSet.edgeOfArrowVertex w.1).down.hom) hact h₁ h₂

/-- Characterisation: the universal functor `O^⊗ → RLax(O)^⊗` lies over `N(Fin∗)`. -/
theorem rightLaxEnvelope_unit_proj {O : SSet.{0}} (q : O ⟶ SSet.finPointedNerve.{0}) :
    SSet.rightLaxEnvelope.unit q ≫ SSet.rightLaxEnvelope.proj q = q := by
  have h : SSet.selfEnvelope.diagonal (𝟙 SSet.finPointedNerve.{0}) ≫
      SSet.operadicEnvelope.arrow (𝟙 _) (𝟙 _) = curry (snd Δ[1] _) := by
    rw [SSet.selfEnvelope.diagonal, SSet.operadicEnvelope.arrow, pullback.lift_snd_assoc]
    exact SSet.Subcomplex.lift_ι _ _
  have h' : curry (snd Δ[1] SSet.finPointedNerve.{0}) ≫
      SSet.evalAt _ (SSet.stdSimplex.obj₀Equiv.symm 1) = 𝟙 _ := by
    rw [SSet.evalAt, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
    have : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
        (curry (snd Δ[1] SSet.finPointedNerve.{0})) =
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
          Δ[1] ◁ curry (snd Δ[1] _) := by
      simp only [lift_whiskerLeft, Category.id_comp]
    rw [this, Category.assoc, ← uncurry_eq, uncurry_curry, lift_snd]
  simp only [SSet.operadicEnvelope.arrow] at h
  simp only [SSet.rightLaxEnvelope.unit, SSet.rightLaxEnvelope.proj, SSet.operadicEnvelope.proj,
    SSet.operadicEnvelope.arrow, Category.assoc, pullback.lift_snd_assoc, reassoc_of% h, h',
    Category.comp_id]

/-- Test (`LLax(∗) = fSet^op ∋ ∅`): `LLax(∗)` has an object over `⟨1⟩` whose
`O^⊗`-component is `⟨0⟩`. -/
theorem exists_leftLaxEnvelope_pt_empty :
    ∃ v : (SSet.leftLaxEnvelope (𝟙 SSet.finPointedOpNerve.{0}) : SSet.{0}) _⦋0⦌,
      ((SSet.leftLaxEnvelope.proj _).app _ v).down.obj 0 = op (FinPointed.of 1) ∧
      (((SSet.leftLaxEnvelope _).ι ≫ fst _ _).app _ v).down.obj 0 = op (FinPointed.of 0) :=
  ⟨Subtype.mk (Prod.mk (ULift.up (ComposableArrows.mk₀ (op (FinPointed.of 0))))
    (ULift.up (ComposableArrows.mk₀
      (op ⟨Arrow.mk (FinPointed.fold 0), isActive_fold_zero⟩)))) rfl, rfl, rfl⟩

/-- Non-instance: `LLax(∗)` has no object over `⟨0⟩` with `O^⊗`-component `⟨1⟩`. -/
theorem not_exists_leftLaxEnvelope_pt_one_zero :
    ¬ ∃ v : (SSet.leftLaxEnvelope (𝟙 SSet.finPointedOpNerve.{0}) : SSet.{0}) _⦋0⦌,
      (((SSet.leftLaxEnvelope _).ι ≫ fst _ _).app _ v).down.obj 0 = op (FinPointed.of 1) ∧
      ((SSet.leftLaxEnvelope.proj _).app _ v).down.obj 0 = op (FinPointed.of 0) := by
  rintro ⟨v, h₁, h₂⟩
  have hv := v.2
  change _ = _ at hv
  exact not_isActive_one_zero _
    (((((SSet.leftLaxEnvelope _).ι ≫ snd _ _).app _ v).down.obj 0).unop.2)
    (congrArg unop ((congrArg (fun x => ULift.down x |>.obj 0) hv).symm.trans h₁))
    (congrArg unop h₂)

/-- Characterisation: the universal functor `O^⊗ → LLax(O)^⊗` lies over `N(Fin∗ᵒᵖ)`. -/
theorem leftLaxEnvelope_unit_proj {O : SSet.{0}} (q : O ⟶ SSet.finPointedOpNerve.{0}) :
    SSet.leftLaxEnvelope.unit q ≫ SSet.leftLaxEnvelope.proj q = q := by
  simp only [SSet.leftLaxEnvelope.unit, SSet.leftLaxEnvelope.proj]
  rfl

end GrayProductSanity
