import Canon.AlgebraicTopology.Quasicategory.Exodromy
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty

universe u

open CategoryTheory Limits Opposite Simplicial Topology TopologicalSpace SSet MonoidalCategory

noncomputable section

namespace ExodromySanity

/-- A fibre of `p : M ⟶ Δ¹` without vertices has no finite limits (no final object). -/
theorem not_hasFiniteLimits_fibre {M : SSet.{u}} (p : M ⟶ Δ[1]) (i : Fin 2)
    (h : ∀ x : M _⦋0⦌, stdSimplex.obj₀Equiv (p.app _ x) ≠ i) :
    ¬ HasFiniteColimits (correspondenceFiber p i).op := by
  intro hc
  obtain ⟨c, -⟩ := hc ((⊥ : Δ[0].Subcomplex) : SSet.{u}) (Subcomplex.isInitialBot.to _)
  obtain ⟨x, hx⟩ := opObjEquiv (coconeApex c)
  exact h x (by simpa using hx (𝟙 _))

/-- A point lying over the vertex `0` of `Δ¹` is not a left exact correspondence: its fibre
`M₁` is empty, so has no final object (the limit of the empty diagram).
Catalogue: ht-def-left-exact-correspondence. -/
theorem isEmpty_leftExactCorrespondence_over_zero :
    IsEmpty (LeftExactCorrespondence
      (const (stdSimplex.obj₀Equiv.symm 0) : nerve (Discrete PUnit.{1}) ⟶ Δ[1])) :=
  ⟨fun L => not_hasFiniteLimits_fibre _ 1 (fun _ => by
    change stdSimplex.obj₀Equiv (Δ[1].map _ (stdSimplex.obj₀Equiv.symm 0)) ≠ 1; decide)
    L.hasFiniteLimits₁⟩

/-- A point lying over the vertex `1` of `Δ¹` is not a left exact correspondence: its fibre
`M₀` is empty, so has no final object.
Catalogue: ht-def-left-exact-correspondence. -/
theorem isEmpty_leftExactCorrespondence_over_one :
    IsEmpty (LeftExactCorrespondence
      (const (stdSimplex.obj₀Equiv.symm 1) : nerve (Discrete PUnit.{1}) ⟶ Δ[1])) :=
  ⟨fun L => not_hasFiniteLimits_fibre _ 0 (fun _ => by
    change stdSimplex.obj₀Equiv (Δ[1].map _ (stdSimplex.obj₀Equiv.symm 1)) ≠ 0; decide)
    L.hasFiniteLimits₀⟩

/-- The discrete correspondence `N(Discrete (Fin 2)) ⟶ Δ¹`: one point over each vertex of `Δ¹`, no
edge between them. -/
def discreteProj : nerve (Discrete (Fin 2)) ⟶ Δ[1] where
  app _ := ↾fun x => stdSimplex.objMk
    ⟨fun i => (x.obj i).as, fun _ _ h => (Discrete.eq_of_hom (x.map (homOfLE h))).le⟩

/-- The discrete correspondence `N(Discrete (Fin 2)) ⟶ Δ¹` is not left exact, by condition (ii):
both fibres are `Δ⁰` (so (i) holds), but the edge `0 → 1` of `Δ¹` has no lift, since every edge of
`N(Discrete (Fin 2))` lies over a degenerate edge.
Catalogue: ht-def-left-exact-correspondence. -/
theorem isEmpty_leftExactCorrespondence_discrete :
    IsEmpty (LeftExactCorrespondence discreteProj) := by
  refine ⟨fun L => ?_⟩
  obtain ⟨f, hf, -, -⟩ := L.isCartesianFibration (stdSimplex.objMk .id)
    (nerveEquiv.symm ⟨1⟩) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  have h0 : (f.obj 0).as = 0 := congrArg (fun x => x 0) hf
  have h1 : (f.obj 1).as = 1 := congrArg (fun x => x 1) hf
  have : (f.obj 0).as = (f.obj 1).as :=
    Discrete.eq_of_hom (X := f.obj 0) (Y := f.obj 1) (f.map (homOfLE (Fin.zero_le 1)))
  rw [h0, h1] at this
  exact absurd this (by decide)

/-- Every open subset of `ℝ` lies in `B(ℝ)` (closed sets of a metric space are `Gδ`).
Catalogue: ht-def-the-poset-b-x-of-open-f-subsets-of-a-stratified-space. -/
theorem exists_fσOpens_real (U : Opens ℝ) : ∃ V : OpenFσ ℝ, V.1 = U :=
  ⟨⟨U, U.isOpen.isClosed_compl.isGδ⟩, rfl⟩

/-- `B(X)` excludes open sets: in Sierpiński space `Prop` the open point `{True}` is not in
`B(Prop)`, since its complement `{False}` is not `Gδ` (the only open set containing `False` is
`Prop` itself).
Catalogue: ht-def-the-poset-b-x-of-open-f-subsets-of-a-stratified-space. -/
theorem sierpinski_true_not_fσOpen : ¬ ∃ V : OpenFσ Prop, (V.1 : Set Prop) = {True} := by
  rintro ⟨⟨V, hV⟩, hVe⟩
  simp only at hVe
  rw [hVe] at hV
  obtain ⟨T, hTo, -, hT⟩ := hV
  have hmem : True ∈ ({True}ᶜ : Set Prop) := by
    rw [hT]
    intro t ht
    have hF : False ∈ t := by
      have : False ∈ ({True}ᶜ : Set Prop) := by simp
      rw [hT] at this
      exact this t ht
    have ht' : t ∈ 𝓝 False := (hTo t ht).mem_nhds hF
    rw [nhds_false] at ht'
    simp only [Filter.mem_top] at ht'
    simp [ht']
  simp at hmem

/-- A vertex lies in a full subcomplex iff it satisfies the predicate. -/
theorem mem_fullSubcomplex_zero {S : SSet.{u}} {P : S _⦋0⦌ → Prop} (x : S _⦋0⦌) :
    x ∈ (S.fullSubcomplex P).obj (op ⦋0⦌) ↔ P x := by
  constructor
  · intro h
    simpa using h (𝟙 _)
  · intro h f
    rw [Subsingleton.elim f (𝟙 _)]
    simpa using h

/-- The empty open set, as an element of `B(X)`. -/
def botF {X : Type u} [TopologicalSpace X] : OpenFσ X := ⟨⊥, by simp⟩

/-- `Δ[1]` is not a Kan complex: the horn `Λ[2, 0]` with vertices `0, 1, 0` (faces
`0 → 1` and `0 → 0`) has no filler, as `[2] → [1]`, `0, 1, 2 ↦ 0, 1, 0` is not monotone. -/
theorem not_kanComplex_stdSimplex_one : ¬ KanComplex (Δ[1] : SSet.{u}) := by
  intro h
  rw [KanComplex.iff] at h
  let f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ Δ[1]) := fun j _ =>
    if j = 1 then SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) else 𝟙 _
  have key : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) =
      SSet.stdSimplex.δ 1 ≫ 𝟙 Δ[1] := by
    rw [Category.comp_id]
    refine (SSet.stdSimplex.map_comp _ _).symm.trans (congrArg _ ?_)
    ext i
    fin_cases i
    rfl
  have hf : horn.IsCompatible f := by
    refine (horn.isCompatible_iff (n := 0) f).2 ?_
    intro j k hj hk hjk
    have e : j = 1 ∧ k = 2 := by revert j k; decide
    obtain ⟨rfl, rfl⟩ := e
    exact key
  obtain ⟨φ, hφ⟩ := h f hf
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.map_surjective φ
  have h1 : SimplexCategory.δ 1 ≫ g = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 1 (by decide)).trans rfl))
  have h2 : SimplexCategory.δ 2 ≫ g = 𝟙 _ :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 2 (by decide)).trans (SSet.stdSimplex.map_id _).symm))
  have a : g.toOrderHom 1 = 1 := congrArg (fun h => h.toOrderHom 1) h2
  have b : g.toOrderHom 2 = 0 := congrArg (fun h => h.toOrderHom 1) h1
  have := g.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [a, b] at this
  exact absurd this (by decide)

/-- Excluding case: the constant presheaf at `Δ[1]` is not a sheaf on `B(X)`, since `Δ[1]` is
not a Kan complex (the horn `Λ[2, 0]` with vertices `0, 1, 0` has no filler). Both sides of its
descent maps are mapping spaces out of nerves, so only the Kan condition excludes it.
Catalogue: ht-def-sheaves-on-the-site-b-x. -/
theorem not_isSheaf_const_stdSimplex_one (X : Type u) [TopologicalSpace X] :
    ¬ OpenFσ.IsSheaf X ((Functor.const (OpenFσ X)ᵒᵖ).obj Δ[1]) :=
  fun hF => not_kanComplex_stdSimplex_one (hF.1 (op botF))

/-- The vertices of the weight `W_R(V)` are the `W ∈ R` with `V ≤ W`.
Catalogue: ht-def-sheaves-on-the-site-b-x. -/
theorem weightSubcomplex_vertex {X : Type u} [TopologicalSpace X] (R : Set (OpenFσ X))
    (V W : OpenFσ X) :
    nerveEquiv.symm W ∈ (OpenFσ.weightSubcomplex X R V).obj (op ⦋0⦌) ↔ W ∈ R ∧ V ≤ W := by
  unfold OpenFσ.weightSubcomplex
  exact (mem_fullSubcomplex_zero _).trans (by simp)

/-- The weight `W_∅` of the empty family is objectwise empty.
Catalogue: ht-def-sheaves-on-the-site-b-x. -/
theorem sieveWeight_empty {X : Type u} [TopologicalSpace X] (V : OpenFσ X) :
    ¬ ((OpenFσ.sieveWeight X ∅).obj (op V)).Nonempty := by
  rintro ⟨x, hx⟩
  unfold OpenFσ.weightSubcomplex at hx
  simpa using (mem_fullSubcomplex_zero _).1 hx

/-- Degenerate case: a sheaf is nonempty on the empty open set. The empty sieve covers `∅`, so
`Map(W_{↓∅}, F) ≃ F(∅)` is weakly equivalent to `Map(W_∅, F) = Δ⁰`.
Catalogue: ht-def-sheaves-on-the-site-b-x. -/
theorem sheaf_nonempty_bot {X : Type u} [TopologicalSpace X] (F : (OpenFσ X)ᵒᵖ ⥤ SSet.{u})
    (hF : OpenFσ.IsSheaf X F) : (F.obj (op botF)).Nonempty := by
  by_contra hK
  obtain ⟨hKan, hdesc⟩ := hF
  have hR : (∅ : Set (OpenFσ X)) ⊆ Set.Iic botF := Set.empty_subset _
  have hw := hdesc botF ∅ hR isLowerSet_empty (by simp [botF])
  have hD : ¬ (Enriched.FunctorCategory.enrichedHom SSet
      (OpenFσ.sieveWeight X (Set.Iic botF)) F).Nonempty := by
    rintro ⟨d⟩
    let τ := (Enriched.FunctorCategory.homEquiv SSet).symm ((SSet.unitHomEquiv _).symm d)
    have : ((OpenFσ.sieveWeight X (Set.Iic botF)).obj (op botF)).Nonempty :=
      ⟨⟨nerveEquiv.symm botF, (mem_fullSubcomplex_zero (S := nerve (OpenFσ X)) _).2
        (by simp)⟩⟩
    exact hK (SSet.nonempty_of_hom (τ.app (op botF)))
  have := hKan (op botF)
  obtain ⟨h, -⟩ := (hw (F.obj (op botF))).1 ((SSet.isInitialOfNotNonempty hD).to _)
  let τ0 : OpenFσ.sieveWeight X ∅ ⟶ F :=
    { app U := (SSet.isInitialOfNotNonempty (sieveWeight_empty U.unop)).to _
      naturality _ _ _ := (SSet.isInitialOfNotNonempty (sieveWeight_empty _)).hom_ext _ _ }
  exact hK ⟨SSet.unitHomEquiv _ (Enriched.FunctorCategory.homEquiv SSet τ0 ≫ h)⟩

/-- An isomorphism of simplicial sets is a weak equivalence. -/
theorem isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SSet.IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨inv f ≫ g, by simpa using Relation.EqvGen.refl g⟩, fun h h' hh => ?_⟩
  have key : ∀ a b : X ⟶ K, Relation.EqvGen (fun a b => Nonempty (SSet.Homotopy a b)) a b →
      Relation.EqvGen (fun a b => Nonempty (SSet.Homotopy a b)) (inv f ≫ a) (inv f ≫ b) := by
    intro a b hab
    induction hab with
    | rel a b H => exact .rel _ _ ⟨SSet.RelativeMorphism.Homotopy.precomp H.some
        (SSet.RelativeMorphism.botEquiv.symm (inv f)) (SSet.Subcomplex.isInitialBot.hom_ext _ _)⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  simpa using key _ _ hh

/-- The enriched hom into an objectwise terminal functor is terminal. -/
theorem isTerminal_enrichedHom {J : Type u} [Category.{u} J] (W F : J ⥤ SSet.{u})
    (hF : ∀ j, IsTerminal (F.obj j)) :
    Nonempty (IsTerminal (Enriched.FunctorCategory.enrichedHom SSet.{u} W F)) := by
  have hT : ∀ i j, IsTerminal ((ihom (W.obj i)).obj (F.obj j)) := fun i j =>
    (hF j).isTerminalObj _ _
  refine ⟨IsTerminal.ofUniqueHom (fun T => end_.lift (fun j => (hT j j).from T)
    (fun _ _ _ => IsTerminal.hom_ext (hT _ _) _ _))
    (fun T m => end_.hom_ext fun j => IsTerminal.hom_ext (hT j j) _ _)⟩

/-- Positive instance: the constant presheaf at the point `Δ⁰` is a sheaf on `B(X)` (`Δ⁰` is
Kan, and both sides of every descent map are points).
Catalogue: ht-def-sheaves-on-the-site-b-x. -/
theorem isSheaf_const_stdSimplex_zero (X : Type u) [TopologicalSpace X] :
    OpenFσ.IsSheaf X ((Functor.const (OpenFσ X)ᵒᵖ).obj Δ[0]) := by
  have hK : KanComplex (Δ[0] : SSet.{u}) := by
    have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    infer_instance
  refine ⟨fun _ => hK, fun U R hR _ _ => ?_⟩
  obtain ⟨h1⟩ := isTerminal_enrichedHom (OpenFσ.sieveWeight X (Set.Iic U))
    ((Functor.const (OpenFσ X)ᵒᵖ).obj Δ[0]) fun _ => stdSimplex.isTerminalObj₀
  obtain ⟨h2⟩ := isTerminal_enrichedHom (OpenFσ.sieveWeight X R)
    ((Functor.const (OpenFσ X)ᵒᵖ).obj Δ[0]) fun _ => stdSimplex.isTerminalObj₀
  have := isIso_of_isTerminal h1 h2 (OpenFσ.descentMap _ hR)
  exact isWeakEquivalence_of_isIso _

section ExitPath

variable {A : Type*} [PartialOrder A] {X : Type u} [TopologicalSpace X]

/-- Trivial stratification: for a constant stratification every singular simplex is an exit
simplex, so `Sing_A(X) = Sing(X)`.
Catalogue: ht-not-the-category-a-x-of-simplicial-sets-over-the-exit-path-categ. -/
theorem isExitSimplex_const (a : A) {n : ℕ} (σ : C(↑(_root_.stdSimplex ℝ (Fin (n + 1))), X)) :
    IsExitSimplex (ContinuousMap.const X (WithUpperSet.toUpperSet a)) σ :=
  ⟨OrderHom.const _ (WithUpperSet.toUpperSet a), fun _ _ _ _ => rfl⟩

/-- `ℝ` stratified over `Prop` by `x ↦ (x ≠ 0)`; the closed stratum is `{0}`. -/
def strat : C(ℝ, WithUpperSet Prop) :=
  ⟨fun x => WithUpperSet.toUpperSet (x ≠ 0),
    (IsUpperSet.WithUpperSetHomeomorph (α := Prop)).symm.continuous.comp
      (continuous_Prop.2 isOpen_ne)⟩

/-- The affine path from `0` (vertex `0`) to `1` (vertex `1`). -/
def pathOut : C(↑(_root_.stdSimplex ℝ (Fin (1 + 1))), ℝ) :=
  ⟨fun t => t.1 1, (continuous_apply 1).comp continuous_subtype_val⟩

/-- The path leaving the closed stratum `{0}` of `ℝ` (stratified over `Prop` by `x ≠ 0`) is an
exit simplex: its chain is `False ≤ True`. It is not an entrance simplex (no chain `a₀ ≥ a₁`).
Catalogue: ht-not-the-category-a-x-of-simplicial-sets-over-the-exit-path-categ. -/
theorem isExitSimplex_pathOut : IsExitSimplex strat pathOut := by
  refine ⟨⟨fun i => WithUpperSet.toUpperSet (i = 1), ?_⟩, fun t i ht hj => ?_⟩
  · intro i j hij hi
    subst hi
    fin_cases j <;> simp_all
    trivial
  simp only [strat, pathOut, WithUpperSet.toUpperSet, ContinuousMap.coe_mk, OrderHom.coe_mk]
  fin_cases i
  · have h1 : t.1 1 = 0 := hj 1 (by decide)
    simp [h1]
  · show (t.1 1 ≠ 0) = ((1 : Fin (1 + 1)) = 1)
    exact propext ⟨fun _ => rfl, fun _ => ht⟩

/-- The affine path from `1` (vertex `0`) to `0` (vertex `1`). -/
def pathIn : C(↑(_root_.stdSimplex ℝ (Fin (1 + 1))), ℝ) :=
  ⟨fun t => t.1 0, (continuous_apply 0).comp continuous_subtype_val⟩

/-- Excluding case: the path entering the closed stratum `{0}` of `ℝ` (stratified over `Prop` by
`x ≠ 0`) is not an exit simplex: the points with `t₁ ≠ 0` must all lie in the stratum `a₁`, but
`t = (0, 1)` maps to `0` and `t = (½, ½)` to `½`.
Catalogue: ht-not-the-category-a-x-of-simplicial-sets-over-the-exit-path-categ. -/
theorem not_isExitSimplex_pathIn : ¬ IsExitSimplex strat pathIn := by
  rintro ⟨a, ha⟩
  have hlast : ∀ j : Fin (1 + 1), ¬ 1 < j := by decide
  have h1 := ha ⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩ 1 (by simp)
    fun j hj => (hlast j hj).elim
  have h2 := ha ⟨![1 / 2, 1 / 2], fun i => by fin_cases i <;> norm_num,
    by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num⟩ 1
    (by norm_num) fun j hj => (hlast j hj).elim
  have h := WithUpperSet.toUpperSet.injective (h1.trans h2.symm)
  change (Pi.single (M := fun _ => ℝ) (1 : Fin (1 + 1)) 1 0 ≠ 0) = ((1 / 2 : ℝ) ≠ 0) at h
  norm_num [Pi.single_apply] at h

end ExitPath

section Comparison

variable {A : Type*} [PartialOrder A] {X : Type u} [TopologicalSpace X]
  (s : C(X, WithUpperSet A))

/-- `Sing_A(X) ⊆ Sing_A(X)` is everything.
Catalogue: ht-con-the-comparison-functor-x. -/
theorem exitPathSubcomplex_univ : exitPathSubcomplex s Set.univ = ⊤ := by
  ext n x
  simp [exitPathSubcomplex]

/-- `Sing_A(∅)` is empty.
Catalogue: ht-con-the-comparison-functor-x. -/
theorem exitPathSubcomplex_empty : exitPathSubcomplex s ∅ = ⊥ := by
  ext n x
  simp only [exitPathSubcomplex, Set.subset_empty_iff, Set.range_eq_empty_iff,
    Set.mem_ofPred_eq]
  constructor
  · intro h
    exact (h.false ⟨_, single_mem_stdSimplex ℝ 0⟩).elim
  · intro h
    simp at h

/-- `θ(∅, Y)` is a point in every degree: the cylinder `Sing_A(∅) × Δⁿ` is empty.
Catalogue: ht-con-the-comparison-functor-x. -/
theorem exodromyComparison_bot (Y : ExitPathSlice s) (n : SimplexCategory) :
    Nonempty ((((exodromyComparison s).obj Y).obj (op botF)).obj (op n)) ∧
      Subsingleton ((((exodromyComparison s).obj Y).obj (op botF)).obj (op n)) := by
  have hE : ¬ (((exitPathCylinder s).obj botF).obj n).left.Nonempty := by
    change ¬ ((exitPathSubcomplex s ((botF : OpenFσ X).1 : Set X)).toSSet ⊗
      SSet.stdSimplex.obj n).Nonempty
    intro h
    have := SSet.nonempty_of_hom (SemiCartesianMonoidalCategory.fst
      (exitPathSubcomplex s ((botF : OpenFσ X).1 : Set X)).toSSet (SSet.stdSimplex.obj n))
    obtain ⟨⟨x, hx⟩⟩ := this
    exact hx ⟨⟨_, single_mem_stdSimplex ℝ 0⟩, rfl⟩
  have hI := SSet.isInitialOfNotNonempty hE
  change Nonempty ((((exitPathCylinder s).obj botF).obj n) ⟶ Y) ∧
    Subsingleton ((((exitPathCylinder s).obj botF).obj n) ⟶ Y)
  exact ⟨⟨Over.homMk (hI.to _) (hI.hom_ext _ _)⟩,
    ⟨fun f g => Over.OverMorphism.ext (hI.hom_ext _ _)⟩⟩

end Comparison

section ComparisonMap

variable {A : Type*} [PartialOrder A] {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X']

/-- `f⁻¹V ∈ B(X')` is the set-theoretic preimage of `V`.
Catalogue: ht-con-the-comparison-natural-transformation-x-x. -/
theorem comap_coe (f : C(X', X)) (V : OpenFσ X) :
    ((OpenFσ.comap f V).1 : Set X') = f ⁻¹' (V.1 : Set X) := rfl

/-- Pulling back along the identity does nothing.
Catalogue: ht-con-the-comparison-natural-transformation-x-x. -/
theorem comap_id (V : OpenFσ X) : OpenFσ.comap (ContinuousMap.id X) V = V := rfl

/-- `Sing_A(f)` carries `Sing_A(f⁻¹S)` into `Sing_A(S)`.
Catalogue: ht-con-the-comparison-natural-transformation-x-x. -/
theorem exitPathMap_subcomplex (s : C(X, WithUpperSet A)) (f : C(X', X)) (S : Set X)
    (n : SimplexCategoryᵒᵖ) (σ : (exitPath (s.comp f)).obj n)
    (hσ : σ ∈ (exitPathSubcomplex (s.comp f) (f ⁻¹' S)).obj n) :
    (exitPathMap f).app n σ ∈ (exitPathSubcomplex s S).obj n := by
  simp [exitPathSubcomplex, exitPathMap] at hσ ⊢
  rintro _ ⟨t, rfl⟩
  exact hσ ⟨t, rfl⟩

/-- Along the identity of `X`, the comparison `Ψ_X → id_* Ψ_X R` is an isomorphism.
Catalogue: ht-con-the-comparison-natural-transformation-x-x. -/
theorem exodromyComparisonMap_id_isIso (s : C(X, WithUpperSet A)) :
    IsIso (exodromyComparisonMap (s := s) (ContinuousMap.id X)) := by
  have : IsIso (exitPathCylinderMap (s := s) (ContinuousMap.id X)) := by
    have : ∀ U n, IsIso (((exitPathCylinderMap (s := s) (ContinuousMap.id X)).app U).app n) := by
      intro U n
      have : IsIso ((Over.forget _).map
          (((exitPathCylinderMap (s := s) (ContinuousMap.id X)).app U).app n)) := by
        change IsIso ((𝟙 (exitPathSubcomplex s U.1).toSSet) ▷ SSet.stdSimplex.obj n)
        infer_instance
      exact isIso_of_reflects_iso _ (Over.forget _)
    have : ∀ U, IsIso ((exitPathCylinderMap (s := s) (ContinuousMap.id X)).app U) :=
      fun U => NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  unfold exodromyComparisonMap
  have h3 := Functor.map_isIso (Functor.whiskeringLeft (OpenFσ X)ᵒᵖ
      (SimplexCategoryᵒᵖ ⥤ (ExitPathSlice s)ᵒᵖ) (SimplexCategoryᵒᵖ ⥤ Type u))
    (Functor.whiskerRight (NatTrans.op (exitPathCylinderMap (s := s)
      (ContinuousMap.id X))) (Functor.opHom SimplexCategory (Over (exitPath s))))
  have h4 := Functor.isIso_whiskerLeft (Functor.whiskeringRight SimplexCategoryᵒᵖ
    (ExitPathSlice s)ᵒᵖ (Type u)) ((Functor.whiskeringLeft (OpenFσ X)ᵒᵖ
      (SimplexCategoryᵒᵖ ⥤ (ExitPathSlice s)ᵒᵖ) (SimplexCategoryᵒᵖ ⥤ Type u)).map
    (Functor.whiskerRight (NatTrans.op (exitPathCylinderMap (s := s)
      (ContinuousMap.id X))) (Functor.opHom SimplexCategory (Over (exitPath s)))))
  have h5 := Functor.isIso_whiskerLeft yoneda ((Functor.whiskeringRight SimplexCategoryᵒᵖ
    (ExitPathSlice s)ᵒᵖ (Type u)).whiskerLeft ((Functor.whiskeringLeft (OpenFσ X)ᵒᵖ
      (SimplexCategoryᵒᵖ ⥤ (ExitPathSlice s)ᵒᵖ) (SimplexCategoryᵒᵖ ⥤ Type u)).map
    (Functor.whiskerRight (NatTrans.op (exitPathCylinderMap (s := s)
      (ContinuousMap.id X))) (Functor.opHom SimplexCategory (Over (exitPath s))))))
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h5 (Iso.isIso_hom _)

end ComparisonMap

end ExodromySanity
