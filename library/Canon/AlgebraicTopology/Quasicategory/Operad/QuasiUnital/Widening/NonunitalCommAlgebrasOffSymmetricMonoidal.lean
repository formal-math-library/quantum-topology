import Canon.AlgebraicTopology.Quasicategory.Operad.QuasiUnital

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

namespace NonunitalCommAlgebrasOffSymmetricMonoidal

/-- `Δ¹ → N(Fin∗)` constant at `⟨0⟩`, the map `q : C^⊗ ⟶ N(Fin∗)` of the instance. -/
def zeroOverDeltaOne : (Δ[1] : SSet.{u}) ⟶ finPointedNerve.{u} := const (finStarVertex 0)

/-- A simplex of `∂Δ¹` is constant: it misses a vertex of `Δ¹`, so it takes the other
value everywhere. -/
theorem boundary_one_apply {m : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj m)
    (i : Fin (m.unop.len + 1)) :
    stdSimplex.asOrderHom s.1 i = stdSimplex.asOrderHom s.1 0 := by
  have hs := s.2
  change ¬ Function.Surjective (stdSimplex.asOrderHom s.1) at hs
  simp only [Function.Surjective, not_forall, not_exists] at hs
  obtain ⟨j, hj⟩ := hs
  have h1 := hj i
  have h2 := hj 0
  have := (stdSimplex.asOrderHom s.1 i).isLt
  have := (stdSimplex.asOrderHom s.1 0).isLt
  have := j.isLt
  rw [Fin.ext_iff] at h1 h2
  exact Fin.ext (by omega)

/-- The map `∂Δ¹ ⟶ Δ¹` that exchanges the two vertices. -/
def boundaryOneSwap : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app m := ↾fun s => stdSimplex.const 1 (Fin.rev (stdSimplex.asOrderHom s.1 0)) m
  naturality m m' φ := by
    ext s
    apply stdSimplex.objEquiv.injective
    ext i
    change (Fin.rev (stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map φ s).1 0) : ℕ) =
      (Fin.rev (stdSimplex.asOrderHom s.1 0) : ℕ)
    rw [← boundary_one_apply s (φ.unop.toOrderHom 0)]
    rfl

/-- The exchange `∂Δ¹ ⟶ Δ¹` does not extend to `Δ¹` (it would need an edge `1 → 0`). -/
theorem not_exists_extension_boundaryOneSwap :
    ¬ ∃ ω : Δ[1] ⟶ (Δ[1] : SSet.{u}), ∂Δ[1].ι ≫ ω = boundaryOneSwap := by
  rintro ⟨ω, hω⟩
  obtain ⟨g, rfl⟩ := stdSimplex.map_surjective ω
  have e0 := congrArg (fun f => stdSimplex.obj₀Equiv (f.app _
    (⟨stdSimplex.obj₀Equiv.symm 0, by simp [boundary_obj_eq_univ]⟩ :
      (∂Δ[1] : SSet.{u}) _⦋0⦌))) hω
  have e1 := congrArg (fun f => stdSimplex.obj₀Equiv (f.app _
    (⟨stdSimplex.obj₀Equiv.symm 1, by simp [boundary_obj_eq_univ]⟩ :
      (∂Δ[1] : SSet.{u}) _⦋0⦌))) hω
  change g.toOrderHom 0 = 1 at e0
  change g.toOrderHom 1 = 0 at e1
  have hm := g.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [e0, e1] at hm
  exact absurd hm (by decide)

/-- `Δ¹ → N(Fin∗)` constant at `⟨0⟩` is not an ∞-operad: clause (2) at `n = 0` asks
every map `∂Δ¹ ⟶ Δ¹` sending the last vertex to `0` to extend to `Δ¹`; the exchange does not. -/
theorem not_isInfinityOperad_zeroOverDeltaOne : ¬ IsInfinityOperad zeroOverDeltaOne.{u} := by
  rintro ⟨-, -, h₂, -⟩
  have hl := h₂ 0 (stdSimplex.obj₀Equiv.symm 0) Fin.elim0
    (by rw [zeroOverDeltaOne, const_app]; rfl) (fun i => i.elim0)
  obtain ⟨ω, hω, -⟩ := hl 0 boundaryOneSwap (fun i => i.elim0) (const (finStarVertex 0))
    (fun i => i.elim0)
    (fun v hv => by
      obtain ⟨w, hw⟩ := v
      change w = _ at hv
      subst hv
      rfl)
    (fun i => i.elim0) (fun i => i.elim0)
    (by rw [zeroOverDeltaOne, comp_const, comp_const])
    (fun i => i.elim0) (fun i => i.elim0)
  exact not_exists_extension_boundaryOneSwap ⟨ω, hω⟩

/-- The assumption that is dropped fails at the instance: `Δ¹ → N(Fin∗)` constant at `⟨0⟩` is not
a symmetric monoidal ∞-category, since it is not an ∞-operad. -/
theorem not_isSymmetricMonoidalInfinityCategory_zeroOverDeltaOne :
    ¬ IsSymmetricMonoidalInfinityCategory zeroOverDeltaOne.{u} :=
  fun h => not_isInfinityOperad_zeroOverDeltaOne h.2

/-- The functor named by a vertex of `Fun_S(A, C)` lies over `S`. -/
lemma toHom_comp {C A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

/-- A vertex lies in the largest subcomplex whose edges have property `R` iff its
degenerate edge has property `R`. -/
lemma mem_largestWith_one_vertex {X : SSet.{u}} {R : X _⦋1⦌ → Prop} {v : X _⦋0⦌} :
    v ∈ (Subcomplex.largestWith X 1 R).obj (op ⦋0⦌) ↔ R (X.map (SimplexCategory.σ 0).op v) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := (Subcomplex.largestWith X 1 R).map (SimplexCategory.σ 0).op h
    simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion,
      Set.mem_image] at h'
    obtain ⟨_, ⟨A, hA, rfl⟩, hs⟩ := h'
    exact hA _ hs
  refine (le_sSup (show Subcomplex.ofSimplex v ∈
    Set.ofPred (fun A : X.Subcomplex => ∀ s ∈ A.obj (op ⦋1⦌), R s) from fun s hs => ?_) : _ ≤ _) _
    (Subcomplex.mem_ofSimplex_obj v)
  obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  rwa [Subsingleton.elim f (SimplexCategory.σ 0)]

/-- The vertex `⟨1⟩` of `Comm^⊗_nu` (its degenerate edge lies over the identity, a
surjection). -/
def commNonunitalVertexOne :
    (nonunitalSuboperad (𝟙 finPointedNerve.{u} ≫ 𝟙 _) : SSet.{u}) _⦋0⦌ :=
  ⟨finStarVertex 1, mem_largestWith_one_vertex.2 fun y => ⟨y, rfl⟩⟩

/-- The declaration at the instance: over `q : Δ¹ → N(Fin∗)` constant at `⟨0⟩`, `CAlg^nu(C)` has
no vertex: the vertex `⟨1⟩` of `Comm^⊗_nu` would go to a vertex of `Δ¹` over `⟨1⟩`. -/
theorem isEmpty_nonunitalCommAlgebras_zeroOverDeltaOne :
    IsEmpty ((nonunitalCommAlgebras zeroOverDeltaOne.{u} : SSet.{u}) _⦋0⦌) := by
  refine ⟨fun v => ?_⟩
  have h := congrArg (fun φ => φ.app _ commNonunitalVertexOne) (toHom_comp v.1)
  simp only [zeroOverDeltaOne, comp_const] at h
  have h' : (0 : ℕ) = 1 := congrArg (fun w : finPointedNerve.{u} _⦋0⦌ => (w.down.obj 0 : ℕ)) h
  exact absurd h' (by decide)

/-- A vertex with property `R` lies in the largest subcomplex whose vertices have
property `R`. -/
lemma mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {v : X _⦋0⦌} (h : R v) :
    v ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  refine (le_sSup (show Subcomplex.ofSimplex v ∈
    Set.ofPred (fun A : X.Subcomplex => ∀ s ∈ A.obj (op ⦋0⦌), R s) from fun s hs => ?_) : _ ≤ _) _
    (Subcomplex.mem_ofSimplex_obj v)
  obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hs
  rwa [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A ⟶ C` over `S`. -/
def vertexOfHom {C A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

/-- The functor underlying the vertex `vertexOfHom F hF` is `F`. -/
lemma toHom_vertexOfHom {C A S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- The discrete simplicial set on the two Booleans: every simplex is a Boolean and every
face and degeneracy map is the identity. -/
abbrev twoPoints : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The vertex `b` of `twoPoints`. -/
def twoPointsVertex (b : Bool) : twoPoints.{u} _⦋0⦌ := ULift.up b

/-- A map into `twoPoints` takes the same value on a simplex and on each of its faces
and degeneracies. -/
lemma twoPoints_app_map {X : SSet.{u}} (ρ : X ⟶ twoPoints.{u}) {m m' : SimplexCategoryᵒᵖ}
    (f : m ⟶ m') (t : X.obj m) : (ρ.app m' (X.map f t) : ULift.{u} Bool) = ρ.app m t :=
  NatTrans.naturality_apply ρ f t

/-- The vertex `k` of the horn `Λ[n + 2, 0]`. -/
def hornVertex {n : ℕ} (k : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm k, by simp⟩

/-- The edge `0 → k` of the horn `Λ[n + 2, 0]`. -/
def hornEdge {n : ℕ} (k : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{u}) _⦋1⦌ :=
  horn.edge (n + 2) 0 0 k (Fin.zero_le _) (by
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
    exact Finset.card_le_two.trans (by omega))

/-- A map from the horn `Λ[n + 2, 0]` to `twoPoints` takes on every simplex the value it
takes on the edge `0 → 1`: a simplex has the value of its vertex `0`, and every vertex `k` has
the value of the vertex `0`, through the edge `0 → k` of the horn. -/
lemma horn_to_twoPoints_apply {n : ℕ} (ρ : (Λ[n + 2, 0] : SSet.{u}) ⟶ twoPoints.{u})
    {m : SimplexCategoryᵒᵖ} (t : (Λ[n + 2, 0] : SSet.{u}).obj m) :
    (ρ.app m t : ULift.{u} Bool) = ρ.app _ (hornEdge (n := n) 1) := by
  have hsrc : ∀ k : Fin (n + 3),
      (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op (hornEdge k) =
        hornVertex 0 :=
    fun k => Subtype.ext (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  have htgt : ∀ k : Fin (n + 3),
      (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op (hornEdge k) =
        hornVertex k :=
    fun k => Subtype.ext (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  have hv : ∀ k : Fin (n + 3),
      (ρ.app _ (hornVertex k) : ULift.{u} Bool) = ρ.app _ (hornEdge (n := n) 1) := fun k => by
    have a₁ := twoPoints_app_map ρ (SimplexCategory.δ (0 : Fin 2)).op (hornEdge k)
    have a₂ := twoPoints_app_map ρ (SimplexCategory.δ (1 : Fin 2)).op (hornEdge k)
    have a₃ := twoPoints_app_map ρ (SimplexCategory.δ (1 : Fin 2)).op (hornEdge (n := n) 1)
    rw [htgt] at a₁
    rw [hsrc] at a₂ a₃
    exact a₁.trans (a₂.symm.trans a₃)
  have hw := twoPoints_app_map ρ (SimplexCategory.const ⦋0⦌ m.unop 0).op t
  have he : (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m.unop 0).op t =
      hornVertex (stdSimplex.obj₀Equiv
        ((Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ m.unop 0).op t).1) :=
    Subtype.ext (stdSimplex.obj₀Equiv.symm_apply_apply _).symm
  rw [he, hv] at hw
  exact hw.symm

/-- For any `G : A ⟶ N(Fin∗)`, every edge of the section `(G, b)` of
`fst : N(Fin∗) × twoPoints → N(Fin∗)` is coCartesian: a horn over a simplex `τ` whose first edge
lies in the copy `b` lies wholly in it (`horn_to_twoPoints_apply`), and `(τ, b)` fills it. -/
lemma isCocartesianEdge_lift_const {A : SSet.{u}} (G : A ⟶ finPointedNerve.{u}) (b : Bool)
    (e : A _⦋1⦌) :
    IsCocartesianEdge (fst finPointedNerve.{u} twoPoints.{u} ≫ 𝟙 _)
      ((lift G (const (twoPointsVertex b))).app _ e) := by
  intro n σ τ hσ sq
  have hw := sq.w
  rw [Category.comp_id] at hw
  refine ⟨⟨{ l := lift τ (const (twoPointsVertex b)), fac_left := ?_, fac_right := ?_ }⟩⟩
  swap
  · rw [Category.comp_id, lift_fst]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, hw]
  · rw [Category.assoc, lift_snd, comp_const]
    ext m t
    refine Eq.trans ?_ (horn_to_twoPoints_apply (σ ≫ snd _ _) t).symm
    change twoPointsVertex b = (snd _ _ : finPointedNerve.{u} ⊗ twoPoints.{u} ⟶ _).app _
      (σ.app _ (hornEdge (n := n) 1))
    erw [hσ]
    rfl

/-- The declaration at the second instance: over `fst : N(Fin∗) × {false, true} → N(Fin∗)` (two
copies of `Comm^⊗`), the section `x ↦ (x, b)` of `Comm^⊗_nu` is a nonunital commutative algebra,
one for each `b`. -/
def copyAlgebra (b : Bool) :
    (nonunitalCommAlgebras (fst finPointedNerve.{u} twoPoints.{u}) : SSet.{u}) _⦋0⦌ :=
  ⟨vertexOfHom (lift ((nonunitalSuboperad (𝟙 finPointedNerve.{u} ≫ 𝟙 _)).ι ≫ 𝟙 _)
      (const (twoPointsVertex b))) (lift_fst _ _),
    mem_largestWith_zero fun e he => by
      rw [toHom_vertexOfHom]
      exact ⟨he.1, isCocartesianEdge_lift_const _ b e⟩⟩

/-- The map `∂Δ¹ ⟶ twoPoints` sending the vertex `0` to `false` and `1` to `true`. -/
def boundaryToTwoPoints : (∂Δ[1] : SSet.{u}) ⟶ twoPoints.{u} where
  app m := ↾fun s => ULift.up (decide (stdSimplex.asOrderHom s.1 0 = 1))
  naturality m m' φ := by
    ext s
    change ULift.up (decide (stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map φ s).1 0 = 1)) =
      ULift.up (decide (stdSimplex.asOrderHom s.1 0 = 1))
    rw [← boundary_one_apply s (φ.unop.toOrderHom 0)]
    rfl

/-- `fst : N(Fin∗) × {false, true} → N(Fin∗)` is not an ∞-operad. Its fibre over `⟨0⟩` is
the two points: clause (2) at `n = 0` asks every map
`∂Δ¹ ⟶ N(Fin∗) × {false, true}` over `⟨0⟩` ending at `(⟨0⟩, true)` to extend to `Δ¹`, and the one
that starts at `(⟨0⟩, false)` does not (an edge of `twoPoints` has one value at both ends). -/
theorem not_isInfinityOperad_fst_twoPoints :
    ¬ IsInfinityOperad (fst finPointedNerve.{u} twoPoints.{u}) := by
  rintro ⟨-, -, h₂, -⟩
  have hl := h₂ 0 ((finStarVertex 0, twoPointsVertex true) :
      (finPointedNerve.{u} ⊗ twoPoints.{u}) _⦋0⦌) Fin.elim0 rfl (fun i => i.elim0)
  obtain ⟨ω, hω, -⟩ := hl 0 (lift (const (finStarVertex 0)) boundaryToTwoPoints)
    (fun i => i.elim0) (const (finStarVertex 0)) (fun i => i.elim0)
    (fun v hv => by
      obtain ⟨w, hw⟩ := v
      change w = _ at hv
      subst hv
      rfl)
    (fun i => i.elim0) (fun i => i.elim0)
    (by rw [comp_const, lift_fst])
    (fun i => i.elim0) (fun i => i.elim0)
  have hv : ∀ k : Fin 2, ((ω ≫ snd _ _).app _ (stdSimplex.obj₀Equiv.symm k) : ULift.{u} Bool) =
      ULift.up (decide (k = 1)) := fun k => by
    have h := congrArg
      (fun f : (∂Δ[1] : SSet.{u}) ⟶ finPointedNerve.{u} ⊗ twoPoints.{u} => (f ≫ snd _ _).app _
      (⟨stdSimplex.obj₀Equiv.symm k, by simp [boundary_obj_eq_univ]⟩ :
        (∂Δ[1] : SSet.{u}) _⦋0⦌)) hω
    dsimp only at h
    rw [Category.assoc, lift_snd] at h
    exact h
  have e₀ := twoPoints_app_map (ω ≫ snd _ _) (SimplexCategory.δ (1 : Fin 2)).op
    (stdSimplex.objEquiv.symm (𝟙 _) : (Δ[1] : SSet.{u}) _⦋1⦌)
  have e₁ := twoPoints_app_map (ω ≫ snd _ _) (SimplexCategory.δ (0 : Fin 2)).op
    (stdSimplex.objEquiv.symm (𝟙 _) : (Δ[1] : SSet.{u}) _⦋1⦌)
  rw [show (Δ[1] : SSet.{u}).map (SimplexCategory.δ (1 : Fin 2)).op
      (stdSimplex.objEquiv.symm (𝟙 _)) = stdSimplex.obj₀Equiv.symm 0 from
    stdSimplex.ext _ _ fun i => by fin_cases i; rfl, hv] at e₀
  rw [show (Δ[1] : SSet.{u}).map (SimplexCategory.δ (0 : Fin 2)).op
      (stdSimplex.objEquiv.symm (𝟙 _)) = stdSimplex.obj₀Equiv.symm 1 from
    stdSimplex.ext _ _ fun i => by fin_cases i; rfl, hv] at e₁
  exact absurd (congrArg ULift.down (e₀.trans e₁.symm)) (by decide)

/-- The same at the second instance, in the source's words: the first projection
`N(Fin∗) × {false, true} → N(Fin∗)` is not a symmetric monoidal ∞-category. -/
theorem not_isSymmetricMonoidalInfinityCategory_fst_twoPoints :
    ¬ IsSymmetricMonoidalInfinityCategory (fst finPointedNerve.{u} twoPoints.{u}) :=
  fun h => not_isInfinityOperad_fst_twoPoints h.2

end NonunitalCommAlgebrasOffSymmetricMonoidal

end SSet
