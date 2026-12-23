import Canon.AlgebraicTopology.Quasicategory.Complicial.Saturated
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

universe u

open CategoryTheory Simplicial MorphismProperty Opposite MonoidalCategory CartesianMonoidalCategory

namespace SSet.Stratified

/-- The empty marked simplicial set. -/
abbrev saturatedSanity_emptyStratified : Stratified.{u} := minimal ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

/-- The nondegenerate edge `0 → 1` of `Δ[1]` is not degenerate. -/
theorem edge_notMem_degenerate :
    stdSimplex.edge 1 0 1 (by decide) ∉ (Δ[1] : SSet.{u}).degenerate 1 := by
  intro h
  rw [mem_degenerate_iff_notMem_nonDegenerate, stdSimplex.mem_nonDegenerate_iff_strictMono] at h
  exact h (by rw [Fin.strictMono_iff_lt_succ]; decide)

/-- `Δ[0]♯` is complicial (every map into it is unique). -/
theorem isComplicial_maximal_stdSimplex_zero : (maximal (Δ[0] : SSet.{u})).IsComplicial :=
  fun _ B _ _ _ ↦ ⟨⟨stdSimplex.isTerminalObj₀.from B.toSSet, fun _ _ _ ↦ trivial⟩,
    Hom.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- `Δ[1]♯` is not complicial: the outer horn `Λ_0[2]` with edges `0 → 1` and `0 → 0` has
no filler. -/
theorem saturatedSanity_not_isComplicial_maximal_stdSimplex_one : ¬ (maximal (Δ[1] : SSet.{u})).IsComplicial := by
  intro hX
  have w : stdSimplex.δ (1 : Fin 2) ≫ 𝟙 (Δ[1] : SSet.{u}) = stdSimplex.δ (1 : Fin 2) ≫
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) := by
    rw [Category.comp_id, stdSimplex.δ_one_eq_const, comp_const]
  let f : (admissibleSimplex.{u} 2 0).restrict Λ[2, 0] ⟶ maximal Δ[1] :=
    ⟨horn₂₀.isPushout.desc _ _ w, fun _ _ _ ↦ trivial⟩
  obtain ⟨g, hg⟩ := hX ((admissibleSimplex.{u} 2 0).restrictι Λ[2, 0])
    (Or.inl (ofHoms.mk (f := fun p : (n : ℕ) × Fin (n + 2) ↦
      (admissibleSimplex.{u} (p.1 + 1) p.2).restrictι Λ[p.1 + 1, p.2]) ⟨1, 0⟩)) f
  obtain ⟨φ, hφ⟩ : ∃ φ : (Δ[2] : SSet.{u}) ⟶ Δ[1], φ = g.hom := ⟨_, rfl⟩
  have H : Λ[2, 0].ι ≫ φ = horn₂₀.isPushout.desc _ _ w := by
    subst hφ
    exact congrArg Hom.hom hg
  have e₂ : stdSimplex.δ (2 : Fin 3) ≫ φ = 𝟙 _ := by
    have := horn₂₀.isPushout.inl_desc _ _ w
    rw [← H, ← Category.assoc] at this
    simpa only [Nat.reduceAdd, Fin.isValue, horn.ι_ι] using this
  have e₁ : stdSimplex.δ (1 : Fin 3) ≫ φ = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    have := horn₂₀.isPushout.inr_desc _ _ w
    rw [← H, ← Category.assoc] at this
    simpa only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, horn.ι_ι] using this
  have a₁ : yonedaEquiv φ 1 = 1 := by
    have := congrArg yonedaEquiv e₂
    rw [stdSimplex.yonedaEquiv_δ_comp] at this
    exact DFunLike.congr_fun this 1
  have a₂ : yonedaEquiv φ 2 = 0 := by
    have := congrArg yonedaEquiv e₁
    rw [stdSimplex.yonedaEquiv_δ_comp] at this
    exact DFunLike.congr_fun this 1
  have h12 : yonedaEquiv φ 1 ≤ yonedaEquiv φ 2 := stdSimplex.monotone_apply _ (by decide)
  rw [a₁, a₂] at h12
  exact absurd h12 (by decide)

/-- A maximally marked simplicial set `X♯` is `n`-trivial for every `n`. -/
theorem isNTrivial_maximal (n : ℕ) (X : SSet.{u}) : (maximal X).IsNTrivial n :=
  fun _ _ ↦ rfl

/-- `Δ[1]♭` is `1`-trivial: it has no nondegenerate simplex of dimension `≥ 2`. -/
theorem isNTrivial_one_minimal_stdSimplex_one : (minimal (Δ[1] : SSet.{u})).IsNTrivial 1 := by
  intro m hm
  refine Set.eq_univ_of_forall fun (x : (Δ[1] : SSet.{u}) _⦋m + 1⦌) ↦ ?_
  refine (mem_degenerate_iff_notMem_nonDegenerate (Δ[1] : SSet.{u}) x).2 fun hx ↦ ?_
  rw [stdSimplex.mem_nonDegenerate_iff_strictMono] at hx
  have h1 := hx (show (⟨0, by omega⟩ : Fin (m + 2)) < ⟨1, by omega⟩ from Fin.mk_lt_mk.2 (by omega))
  have h2 := hx (show (⟨1, by omega⟩ : Fin (m + 2)) < ⟨2, by omega⟩ from Fin.mk_lt_mk.2 (by omega))
  have h3 := (x ⟨2, by omega⟩).isLt
  rw [Fin.lt_def] at h1 h2
  omega

/-- `Δ[1]♭` is not `0`-trivial: its nondegenerate edge is not thin. -/
theorem not_isNTrivial_zero_minimal_stdSimplex_one :
    ¬ (minimal (Δ[1] : SSet.{u})).IsNTrivial 0 := by
  intro h
  have h' : (stdSimplex.edge 1 0 1 (by decide) : (minimal (Δ[1] : SSet.{u})).toSSet _⦋0 + 1⦌) ∈
      (minimal (Δ[1] : SSet.{u})).thin 0 := by
    rw [h 0 le_rfl]
    exact Set.mem_univ _
  exact edge_notMem_degenerate h'

/-- The `n`-core of any marked simplicial set is `n`-trivial. -/
theorem isNTrivial_core (n : ℕ) (X : Stratified.{u}) : ((core n).obj X).IsNTrivial n := by
  intro m hm
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have h := x.2 m (𝟙 _) hm
  exact (by simpa using h : x.1 ∈ X.thin m)

/-- The counit `core_n X ↪ X` is onto (the `n`-core is all of `X`) exactly when `X` is
`n`-trivial. -/
theorem coreSubcomplex_eq_top_iff (n : ℕ) (X : Stratified.{u}) :
    coreSubcomplex n X = ⊤ ↔ X.IsNTrivial n := by
  constructor
  · intro h m hm
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : x ∈ (coreSubcomplex n X).obj (op ⦋m + 1⦌) := by
      rw [h]
      simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ]
    simpa using hx m (𝟙 _) hm
  · intro h
    ext U x
    simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
    intro k f hk
    rw [h k hk]
    exact Set.mem_univ _

/-- The `0`-core of `Δ[1]♭` omits the nondegenerate edge, which is an unmarked face of itself. -/
theorem edge_notMem_coreSubcomplex_zero :
    stdSimplex.edge 1 0 1 (by decide) ∉
      (coreSubcomplex 0 (minimal (Δ[1] : SSet.{u}))).obj (op ⦋1⦌) := by
  intro h
  have h' : (stdSimplex.edge 1 0 1 (by decide) : (minimal (Δ[1] : SSet.{u})).toSSet _⦋0 + 1⦌) ∈
      (minimal (Δ[1] : SSet.{u})).thin 0 :=
    h 0 (𝟙 _) le_rfl
  exact edge_notMem_degenerate h'

/-- The `n`-trivialization of any marked simplicial set is `n`-trivial. -/
theorem isNTrivial_trivialization (n : ℕ) (X : Stratified.{u}) :
    ((trivialization n).obj X).IsNTrivial n :=
  fun _ hm ↦ Set.eq_univ_of_forall fun _ hlt ↦ absurd hlt (not_lt.2 hm)

/-- The `n`-trivialization keeps the marking of `X` on simplices of dimension `m + 1 ≤ n`. -/
theorem trivialization_thin_of_lt (n : ℕ) (X : Stratified.{u}) {m : ℕ} (hm : m < n) :
    ((trivialization n).obj X).thin m = X.thin m :=
  Set.ext fun _ ↦ ⟨fun h ↦ h hm, fun h _ ↦ h⟩

/-- The unit `X ↪ trv_n X` changes no marking exactly when `X` is `n`-trivial. -/
theorem trivialization_thin_eq_iff (n : ℕ) (X : Stratified.{u}) :
    (∀ m, ((trivialization n).obj X).thin m = X.thin m) ↔ X.IsNTrivial n := by
  refine ⟨fun h m hm ↦ (h m).symm.trans (isNTrivial_trivialization n X m hm), fun h m ↦ ?_⟩
  by_cases hm : m < n
  · exact trivialization_thin_of_lt n X hm
  · rw [h m (not_lt.1 hm)]
    exact isNTrivial_trivialization n X m (not_lt.1 hm)

/-- In the odd dual of `Δ[1]♭` the edge `0 → 1` has source (its face `δ 1`) the vertex `1`. -/
theorem oddDual_δ_one_edge :
    stdSimplex.obj₀Equiv ((oddDual.obj (minimal (Δ[1] : SSet.{u}))).toSSet.δ (n := 0) 1
      (stdSimplex.edge 1 0 1 (by decide)) : (Δ[1] : SSet.{u}) _⦋0⦌) = 1 := by
  rfl

/-- An edge is an equivalence in the odd dual iff it is one in `X`: the thin witness of a right
inverse in one is the thin witness of a left inverse in the other. -/
theorem isEquivalenceEdge_oddDual_iff (X : Stratified.{u}) (f : (oddDual.obj X).toSSet _⦋1⦌) :
    (oddDual.obj X).IsEquivalenceEdge f ↔ X.IsEquivalenceEdge (opObjEquiv (X := X.toSSet) f) := by
  have d3 (i : Fin 3) (y : (oddDual.obj X).toSSet _⦋2⦌) :
      (oddDual.obj X).toSSet.δ i y = X.toSSet.δ (n := 1) i.rev y := op_δ X.toSSet i y
  have d2 (i : Fin 2) (y : (oddDual.obj X).toSSet _⦋1⦌) :
      (oddDual.obj X).toSSet.δ i y = X.toSSet.δ (n := 0) i.rev y := op_δ X.toSSet i y
  have s1 (y : (oddDual.obj X).toSSet _⦋0⦌) :
      (oddDual.obj X).toSSet.σ 0 y = X.toSSet.σ (n := 0) 0 y := op_σ X.toSSet 0 y
  constructor
  · rintro ⟨⟨σ, hσ, h1, h2⟩, τ, hτ, h3, h4⟩
    exact ⟨⟨τ, hτ, (d3 0 τ).symm.trans h3, (d3 1 τ).symm.trans (h4.trans ((s1 _).trans
        (congrArg (fun y : X.toSSet _⦋0⦌ ↦ X.toSSet.σ 0 y) (d2 0 f))))⟩,
      σ, hσ, (d3 2 σ).symm.trans h1, (d3 1 σ).symm.trans (h2.trans ((s1 _).trans
        (congrArg (fun y : X.toSSet _⦋0⦌ ↦ X.toSSet.σ 0 y) (d2 1 f))))⟩
  · rintro ⟨⟨σ, hσ, h1, h2⟩, τ, hτ, h3, h4⟩
    exact ⟨⟨τ, hτ, (d3 2 τ).trans h3, (d3 1 τ).trans (h4.trans ((s1 _).trans
        (congrArg (fun y : X.toSSet _⦋0⦌ ↦ X.toSSet.σ 0 y) (d2 1 f))).symm)⟩,
      σ, hσ, (d3 0 σ).trans h1, (d3 1 σ).trans (h2.trans ((s1 _).trans
        (congrArg (fun y : X.toSSet _⦋0⦌ ↦ X.toSSet.σ 0 y) (d2 0 f))).symm)⟩

/-- A strict complicial set is a complicial set. -/
theorem IsStrictComplicial.isComplicial {X : Stratified.{u}} (hX : X.IsStrictComplicial) :
    X.IsComplicial :=
  fun _ _ j hj f ↦ (hX j hj f).exists

/-- Extensions into a strict complicial set along an elementary marked anodyne extension are
unique. -/
theorem IsStrictComplicial.hom_ext {X A B : Stratified.{u}} (hX : X.IsStrictComplicial)
    {j : A ⟶ B} (hj : elementaryMarkedAnodyneExtensions j) {g g' : B ⟶ X} (h : j ≫ g = j ≫ g') :
    g = g' :=
  (hX j hj (j ≫ g)).unique rfl h.symm

/-- `Δ[0]♯` is a strict complicial set. -/
theorem isStrictComplicial_maximal_stdSimplex_zero :
    (maximal (Δ[0] : SSet.{u})).IsStrictComplicial :=
  fun _ B _ _ _ ↦ ⟨⟨stdSimplex.isTerminalObj₀.from B.toSSet, fun _ _ _ ↦ trivial⟩,
    Hom.ext (stdSimplex.isTerminalObj₀.hom_ext _ _),
    fun _ _ ↦ Hom.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- Every identity edge `σ₀ x` is an equivalence, witnessed by `σ₀ σ₀ x` on both sides. -/
theorem isEquivalenceEdge_σ_zero (X : Stratified.{u}) (x : X.toSSet _⦋0⦌) :
    X.IsEquivalenceEdge (X.toSSet.σ 0 x) := by
  have key : ∀ {k : ℕ} (a b : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋k⦌),
      X.toSSet.map a x = X.toSSet.map b x :=
    fun a b ↦ congrArg (fun φ ↦ X.toSSet.map φ x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  have hd : X.toSSet.σ 0 (X.toSSet.σ 0 x) ∈ X.thin 1 :=
    X.degenerate_subset 1 (σ_mem_degenerate _ _ _)
  refine ⟨⟨_, hd, ?_, ?_⟩, ⟨_, hd, ?_, ?_⟩⟩ <;>
    simp only [SimplicialObject.δ, SimplicialObject.σ, ← Functor.map_comp_apply] <;> exact key _ _

/-- The thin edge `0 → 1` of `Δ[1]♯` is not an equivalence: no 2-simplex of `Δ[1]` has
`δ 2 = (0 → 1)` and `δ 1 = (0 → 0)`. -/
theorem not_isEquivalenceEdge_maximal_stdSimplex_one :
    ¬ (maximal (Δ[1] : SSet.{u})).IsEquivalenceEdge (stdSimplex.edge 1 0 1 (by decide)) := by
  have key : ∀ s : (Δ[1] : SSet.{u}) _⦋2⦌,
      (Δ[1] : SSet.{u}).δ 2 s = stdSimplex.edge 1 0 1 (by decide) →
      (Δ[1] : SSet.{u}).δ 1 s =
        (Δ[1] : SSet.{u}).σ 0 ((Δ[1] : SSet.{u}).δ 1 (stdSimplex.edge 1 0 1 (by decide))) →
      False := by
    intro s h2 h1
    have a : s 1 = 1 := DFunLike.congr_fun h2 1
    have b : s 2 = 0 := DFunLike.congr_fun h1 1
    have h12 := stdSimplex.monotone_apply s (show (1 : Fin 3) ≤ 2 by decide)
    simp only [a, b] at h12
    exact absurd h12 (by decide)
  rintro ⟨⟨σ, -, h2, h1⟩, -⟩
  exact key σ h2 h1

/-- A maximally marked complicial set is 1-saturated. -/
theorem isOneSaturated_maximal (S : SSet.{u}) (hS : (maximal S).IsComplicial) :
    (maximal S).IsOneSaturated :=
  ⟨hS, fun _ _ ↦ trivial⟩

/-- `Δ[1]♯` marks every edge but is not 1-saturated: it is not complicial. -/
theorem not_isOneSaturated_maximal_stdSimplex_one :
    ¬ (maximal (Δ[1] : SSet.{u})).IsOneSaturated :=
  fun h ↦ saturatedSanity_not_isComplicial_maximal_stdSimplex_one h.1

/-- The identity of a complicial set is an equivalence (constant homotopies). -/
theorem complicialEquivalences_id (A : Stratified.{u}) (hA : A.IsComplicial) :
    complicialEquivalences (𝟙 A) := by
  let p : cylinder A ⟶ A := ⟨fst A.toSSet Δ[1], fun _ _ h ↦ h⟩
  exact ⟨hA, hA, 𝟙 A, p, p, ι₀_fst _, (ι₁_fst _).trans (Category.comp_id _).symm,
    (ι₀_fst _).trans (Category.comp_id _).symm, ι₁_fst _⟩

/-- The identity of `Δ[1]♯` is not an equivalence of complicial sets: `Δ[1]♯` is not complicial. -/
theorem not_complicialEquivalences_id_maximal_stdSimplex_one :
    ¬ complicialEquivalences (𝟙 (maximal (Δ[1] : SSet.{u}))) :=
  fun h ↦ saturatedSanity_not_isComplicial_maximal_stdSimplex_one h.1

/-- The map `∅ ⟶ Δ[0]♯` of complicial sets is not an equivalence: there is no map back. -/
theorem not_complicialEquivalences_empty_maximal_stdSimplex_zero :
    ¬ complicialEquivalences (⟨stdSimplex.isTerminalObj₀.from _, fun _ _ _ ↦ trivial⟩ :
      saturatedSanity_emptyStratified.{u} ⟶ maximal Δ[0]) := by
  rintro ⟨-, -, g, -⟩
  exact absurd (g.hom.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)).2
    (by simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false,
      not_false_eq_true])

/-- The odd dual keeps the marking: the nondegenerate edge `0 → 1` of `Δ[1]♯` stays thin in the
odd dual (a dual that forgot the marking would leave it unmarked). -/
theorem edge_mem_thin_oddDual_maximal_stdSimplex_one :
    (stdSimplex.edge 1 0 1 (by decide) :
        (oddDual.obj (maximal (Δ[1] : SSet.{u}))).toSSet _⦋0 + 1⦌) ∈
      (oddDual.obj (maximal (Δ[1] : SSet.{u}))).thin 0 :=
  trivial

/-- The cylinder `A ⊗ Δ[1]♯` marks by the first factor only: over `Δ[0]♯` the edge lying over the
nondegenerate edge `0 → 1` of `Δ[1]` is thin (it would not be in `A ⊗ Δ[1]♭`). -/
theorem edge_mem_thin_cylinder_maximal_stdSimplex_zero :
    ((stdSimplex.edge 0 0 0 le_rfl, stdSimplex.edge 1 0 1 (by decide)) :
        (cylinder (maximal (Δ[0] : SSet.{u}))).toSSet _⦋0 + 1⦌) ∈
      (cylinder (maximal (Δ[0] : SSet.{u}))).thin 0 :=
  trivial

/-- An equivalence edge `f : x → y` carries a thin witness `τ` (with `δ 0 τ = f`, `δ 1 τ = id_y`)
of a left inverse as well as the witness `σ` of a right inverse: a one-sided definition fails this
on an edge with a thin right-inverse 2-simplex and no thin left-inverse one. -/
theorem IsEquivalenceEdge.exists_thin_left_witness {X : Stratified.{u}} {f : X.toSSet _⦋1⦌}
    (h : X.IsEquivalenceEdge f) :
    ∃ τ ∈ X.thin 1, X.toSSet.δ 0 τ = f ∧ X.toSSet.δ 1 τ = X.toSSet.σ 0 (X.toSSet.δ 0 f) :=
  h.2

end SSet.Stratified
