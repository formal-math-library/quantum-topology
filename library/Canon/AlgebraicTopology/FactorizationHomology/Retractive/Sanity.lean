import Canon.AlgebraicTopology.FactorizationHomology.Retractive
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Basic

open CategoryTheory Limits MonoidalCategory TopologicalSpace Topology Opposite

noncomputable section

namespace RetractiveSpace.Sanity

/-- The one-point space. -/
abbrev pt : TopCat.{0} := TopCat.of PUnit.{1}

/-- `S⁰ = Bool` over the point, based at `true`. -/
def boolOverPoint : RetractiveSpace pt :=
  mk' (E := TopCat.of Bool) (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))
    (TopCat.ofHom (ContinuousMap.const _ true)) (by ext)

/-- The trivial retractive space `B = B = B`. -/
def trivialRS (B : TopCat.{0}) : RetractiveSpace B := mk' (𝟙 B) (𝟙 B) (Category.id_comp _)

/-- `M × Bool → M` with section `m ↦ (m, true)`. -/
def trivialBundle (M : TopCat.{0}) : RetractiveSpace M :=
  mk' (E := TopCat.of (M × Bool)) (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)
    (TopCat.ofHom ⟨fun m => (m, true), continuous_id.prodMk continuous_const⟩) (by ext; rfl)

/-- The discrete space `ℕ`. -/
abbrev natSpace : TopCat.{0} := TopCat.of ℕ

/-- All homotopy groups of a subsingleton space are trivial. -/
theorem subsingleton_pi {Y : Type} [TopologicalSpace Y] [Subsingleton Y] (k : ℕ) (y : Y) :
    Subsingleton (π_ k Y y) :=
  ⟨Quotient.ind₂ (motive := fun c d : π_ k Y y => c = d) fun p q =>
    congrArg (Quotient.mk _) (GenLoop.ext p q fun _ => Subsingleton.elim _ _)⟩

section Contraction

open unitInterval

/-- `Y` has a based contraction onto `y`, a homotopy rel `y` from `id` to `const y`. -/
abbrev BasedContraction (Y : Type) [TopologicalSpace Y] (y : Y) : Prop :=
  Nonempty ((ContinuousMap.id Y).HomotopyRel (ContinuousMap.const Y y) {y})

/-- A based contraction kills every homotopy group. -/
theorem subsingleton_pi_of_basedContraction {Y : Type} [TopologicalSpace Y] {y : Y}
    (hY : BasedContraction Y y) (k : ℕ) : Subsingleton (π_ k Y y) := by
  obtain ⟨H⟩ := hY
  have key : ∀ p : GenLoop (Fin k) Y y, GenLoop.Homotopic p GenLoop.const := fun p =>
    ⟨{ toHomotopy := H.toHomotopy.compContinuousMap p.1
       prop' := fun t c hc => by
         change H (t, p.1 c) = p.1 c
         rw [p.2 c hc]
         exact H.eq_fst t rfl }⟩
  exact ⟨Quotient.ind₂ fun p q => Quotient.sound ((key p).trans (key q).symm)⟩

theorem basedContraction_loop {P : PointedTopCat.{0}} (hP : BasedContraction P.right P.pt) :
    BasedContraction (PointedTopCat.loop.obj P).right (PointedTopCat.loop.obj P).pt := by
  obtain ⟨H⟩ := hP
  have h0 : ∀ t, H (t, P.pt) = P.pt := fun t => H.eq_fst t rfl
  let F : I × Path P.pt P.pt → Path P.pt P.pt := fun r =>
    ⟨⟨fun s => H (r.1, r.2 s), H.continuous.comp (continuous_const.prodMk r.2.continuous)⟩,
      by simp only [Path.source, h0],
      by simp only [Path.target, h0]⟩
  have hF : Continuous F := Path.continuous_uncurry_iff.1 <| H.continuous.comp <|
    (continuous_fst.comp continuous_fst).prodMk
      (Path.continuous_uncurry_iff.2 continuous_id |>.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  exact ⟨{ toFun := F
           continuous_toFun := hF
           map_zero_left := fun (γ : Path P.pt P.pt) =>
             Path.ext (funext fun s => H.apply_zero (γ s))
           map_one_left := fun (γ : Path P.pt P.pt) =>
             Path.ext (funext fun s => H.apply_one (γ s))
           prop' := fun t γ hγ => by
             rw [Set.mem_singleton_iff.1 hγ]
             exact Path.ext (funext fun _ => h0 t) }⟩

/-- A based contraction of `P` induces one of every `ΩⁿP`. -/
theorem basedContraction_iteratedLoop : ∀ (n : ℕ) {P : PointedTopCat.{0}},
    BasedContraction P.right P.pt → BasedContraction ((PointedTopCat.iteratedLoop n).obj P).right
      ((PointedTopCat.iteratedLoop n).obj P).pt
  | 0, _, h => h
  | n + 1, _, h => basedContraction_iteratedLoop n (basedContraction_loop h)

/-- The homotopy fibre `{(x, γ) | γ(0) = b, γ(1) = x}` of `B = B = B` over `b` contracts
onto its basepoint `(b, const b)` by running `γ` back along itself. -/
theorem basedContraction_fiber_trivialRS (B : TopCat.{0}) (b : B) :
    BasedContraction ((trivialRS B).fiber b).right ((trivialRS B).fiber b).pt := by
  let G : C((I × C(I, B)) × I, B) :=
    ⟨fun r => r.1.2 (σ r.1.1 * r.2), by fun_prop⟩
  refine ⟨{ toFun := fun r => ⟨(r.2.1.2 (σ r.1), G.curry (r.1, r.2.1.2)), ?_, ?_⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · change r.2.1.2 (σ r.1 * 0) = b
    rw [mul_zero]
    exact r.2.2.1
  · change r.2.1.2 (σ r.1 * 1) = r.2.1.2 (σ r.1)
    rw [mul_one]
  · have hγ : Continuous (fun r : I × ((trivialRS B).fiber b).right => r.2.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    exact ((continuous_eval.comp (hγ.prodMk (continuous_symm.comp continuous_fst))).prodMk
      (G.curry.continuous.comp (continuous_fst.prodMk hγ))).subtype_mk _
  · intro x
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s => ?_))
    · change x.1.2 (σ 0) = x.1.1
      rw [symm_zero]
      exact x.2.2
    · change x.1.2 (σ 0 * s) = x.1.2 s
      rw [symm_zero, one_mul]
  · intro x
    refine Subtype.ext (Prod.ext ?_ (ContinuousMap.ext fun s => ?_))
    · change x.1.2 (σ 1) = b
      rw [symm_one]
      exact x.2.1
    · change x.1.2 (σ 1 * s) = b
      rw [symm_one, zero_mul]
      exact x.2.1
  · rintro t x rfl
    rfl

/-- The point `(x, const)` of the homotopy fibre of `S⁰` over the point. -/
def boolFiberPoint (x : Bool) : (boolOverPoint.fiber PUnit.unit).right :=
  (⟨(x, ContinuousMap.const I PUnit.unit), rfl, rfl⟩ :
    {p : Bool × C(I, PUnit.{1}) // p.2 0 = PUnit.unit ∧ p.2 1 = PUnit.unit})

/-- The first coordinate `(x, γ) ↦ x` of the homotopy fibre of `S⁰`, into discrete
`Bool`. -/
theorem continuous_boolFiber_fst :
    Continuous (fun z : (boolOverPoint.fiber PUnit.unit).right => @id Bool z.1.1) :=
  continuous_fst.comp continuous_subtype_val

end Contraction

/-- The section of a retractive space is injective (it is split by the retraction).
Catalogue: qt-def-retractive-space-over-b. -/
theorem sect_injective {B : TopCat.{0}} (X : RetractiveSpace B) : Function.Injective X.sect.hom :=
  fun a b h => (congrArg (fun φ : B ⟶ B => φ.hom a) X.sect_proj).symm.trans
    ((congrArg X.proj.hom h).trans (congrArg (fun φ : B ⟶ B => φ.hom b) X.sect_proj))

/-- A morphism of retractive spaces commutes with the retractions and with the sections.
Catalogue: qt-def-retractive-space-over-b. -/
theorem hom_proj_sect {B : TopCat.{0}} {X Y : RetractiveSpace B} (φ : X ⟶ Y) :
    φ.right.left ≫ Y.proj = X.proj ∧ X.sect ≫ φ.right.left = Y.sect :=
  ⟨Over.w φ.right, congrArg (fun ψ => ψ.left) (Under.w φ)⟩

/-- The retractive space built from `(p, s)` has retraction `p` and section `s`.
Catalogue: qt-def-retractive-space-over-b. -/
theorem mk'_proj_sect {B E : TopCat.{0}} (p : E ⟶ B) (s : B ⟶ E) (h : s ≫ p = 𝟙 B) :
    (mk' p s h).proj = p ∧ (mk' p s h).sect = s :=
  ⟨rfl, rfl⟩

/-- The trivial retractive space `B = B = B` is a zero object of `Spaces_B`.
Catalogue: qt-def-retractive-space-over-b. -/
theorem isZero_trivialRS (B : TopCat.{0}) : IsZero (trivialRS B) := by
  have hT : IsTerminal (Over.mk (𝟙 B)) := Over.mkIdTerminal
  refine ⟨fun Y => ⟨⟨⟨Under.mkIdInitial.to Y⟩, fun _ => Under.mkIdInitial.hom_ext _ _⟩⟩,
    fun Y => ⟨⟨⟨Under.homMk (hT.from (Comma.right Y)) (hT.hom_ext _ _)⟩, fun _ => ?_⟩⟩⟩
  ext1
  exact hT.hom_ext _ _

/-- Every retractive space is `0`-connective.
Catalogue: qt-def-n-connective-retractive-space-over-b. -/
theorem isConnective_zero {B : TopCat.{0}} (X : RetractiveSpace B) : X.IsConnective 0 :=
  fun _ _ hk => absurd hk (Nat.not_lt_zero _)

/-- `S⁰` over a point is not `1`-connective: its homotopy fibre is disconnected.
Catalogue: qt-def-n-connective-retractive-space-over-b. -/
theorem not_isConnective_one_boolOverPoint : ¬ boolOverPoint.IsConnective 1 := by
  intro h
  have := h PUnit.unit 0 Nat.one_pos
  have hZ : Subsingleton (ZerothHomotopy (boolOverPoint.fiber PUnit.unit).right) :=
    (HomotopyGroup.pi0EquivZerothHomotopy
      (x := (boolOverPoint.fiber PUnit.unit).pt)).symm.subsingleton
  obtain ⟨γ⟩ := Quotient.exact (hZ.elim (Quotient.mk (pathSetoid _) (boolFiberPoint true))
    (Quotient.mk (pathSetoid _) (boolFiberPoint false)))
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
    (continuous_boolFiber_fst.comp γ.continuous) (x := 0) (y := 1)
  rw [Function.comp_apply, Function.comp_apply, γ.source, γ.target] at this
  exact Bool.noConfusion this

/-- The trivial retractive space `B = B = B` is `n`-connective for every `n`: its homotopy fibres
are contractible.
Catalogue: qt-def-n-connective-retractive-space-over-b. -/
theorem trivialRS_isConnective (B : TopCat.{0}) (n : ℕ) : (trivialRS B).IsConnective n :=
  fun b k _ => subsingleton_pi_of_basedContraction (basedContraction_fiber_trivialRS B b) k

/-- `Ω⁰_B X` at `b` is the homotopy fibre: for `S⁰` over a point it has two points.
Catalogue: qt-con-n-fold-loop-space-functor-associated-to-a-retractive-space. -/
theorem not_subsingleton_fiberLoop_zero :
    ¬ Subsingleton (boolOverPoint.fiberLoop 0 PUnit.unit).right := fun h =>
  Bool.noConfusion (congrArg (fun z : (boolOverPoint.fiber PUnit.unit).right => @id Bool z.1.1)
    (@Subsingleton.elim (boolOverPoint.fiber PUnit.unit).right h (boolFiberPoint true)
      (boolFiberPoint false)))

/-- For the trivial retractive space every `Ωⁿ X_b` is weakly contractible (loops in the
homotopy fibre, not in `X`).
Catalogue: qt-con-n-fold-loop-space-functor-associated-to-a-retractive-space. -/
theorem subsingleton_pi_fiberLoop_trivialRS (B : TopCat.{0}) (n k : ℕ) (b : B) :
    Subsingleton (π_ k ((trivialRS B).fiberLoop n b).right ((trivialRS B).fiberLoop n b).pt) :=
  subsingleton_pi_of_basedContraction
    (basedContraction_iteratedLoop n (basedContraction_fiber_trivialRS B b)) k

/-- Over a compact `M`, every section over `f` is compactly supported.
Catalogue: qt-def-compactly-supported-section. -/
theorem compactlySupportedSections_of_compactSpace {B : TopCat.{0}} (X : RetractiveSpace B)
    {M : Type} [TopologicalSpace M] [CompactSpace M] (f : C(M, B)) (g : C(M, X.total))
    (hg : ∀ m, X.proj.hom (g m) = f m) :
    ∃ g' : X.compactlySupportedSections f, (g' : {g : C(M, X.total) // _}).1 = g :=
  ⟨(⟨g, hg, Set.univ, isCompact_univ, fun m hm => absurd (Set.mem_univ m) hm⟩ :
    {g : C(M, X.total) // (∀ m, X.proj.hom (g m) = f m) ∧
      ∃ K : Set M, IsCompact K ∧ ∀ m ∉ K, g m = X.sect.hom (f m)}), rfl⟩

/-- Over the noncompact discrete `ℕ`, a compactly supported section of `S⁰` meets the
basepoint `true` (the constant section `false` is not compactly supported).
Catalogue: qt-def-compactly-supported-section. -/
theorem compactlySupportedSections_nat_meets_basepoint
    (g : boolOverPoint.compactlySupportedSections (ContinuousMap.const ℕ PUnit.unit)) :
    ∃ m, (g : {g : C(ℕ, boolOverPoint.total) // _}).1 m = true := by
  obtain ⟨g, -, K, hK, hg⟩ := g
  obtain ⟨m, hm⟩ := (isCompact_iff_finite.1 hK).infinite_compl.nonempty
  exact ⟨m, hg m hm⟩

/-- Every stage map `{g over f | g = s ∘ f off K} → Γ_c(M, X)` (compact-open subspace topology on
the stage) is continuous: `Γ_c(M, X)` carries the colimit topology of its stages.
Catalogue: qt-def-compactly-supported-section. -/
theorem continuous_compactlySupportedSections_stage {B : TopCat.{0}} (X : RetractiveSpace B)
    {M : Type} [TopologicalSpace M] (f : C(M, B)) (K : Compacts M) :
    Continuous[((X.sectionsSupportedIn f).obj K).str, (X.compactlySupportedSections f).str]
      fun g : (X.sectionsSupportedIn f).obj K =>
        ((⟨g.1, g.2.1, K, K.isCompact, g.2.2⟩ : {g : C(M, X.total) //
          (∀ m, X.proj.hom (g m) = f m) ∧ ∃ K : Set M, IsCompact K ∧
            ∀ m ∉ K, g m = X.sect.hom (f m)}) : X.compactlySupportedSections f) :=
  continuous_iff_coinduced_le.2 (le_iSup (fun K : Compacts M => TopologicalSpace.coinduced
    (fun g : {g : C(M, X.total) // (∀ m, X.proj.hom (g m) = f m) ∧
      ∀ m ∉ K, g m = X.sect.hom (f m)} => (⟨g.1, g.2.1, K, K.isCompact, g.2.2⟩ :
        {g : C(M, X.total) // (∀ m, X.proj.hom (g m) = f m) ∧
          ∃ K : Set M, IsCompact K ∧ ∀ m ∉ K, g m = X.sect.hom (f m)})) inferInstance) K)

/-- Over a compact `M`, `Γ_c(M, X) ≅ Map_{/B}(M, X)`, the whole space of sections.
Catalogue: qt-def-compactly-supported-sections-of-a-fibration. -/
theorem compactlySupportedSectionsColim_of_compactSpace {B : TopCat.{0}} (X : RetractiveSpace B)
    {M : Type} [TopologicalSpace M] [CompactSpace M] (f : C(M, B)) :
    Nonempty (X.compactlySupportedSectionsColim f ≅
      TopCat.of {g : C(M, X.total) // ∀ m, X.proj.hom (g m) = f m}) :=
  ⟨colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal isTerminalTop _⟩ ≪≫
    TopCat.isoOfHomeo (Homeomorph.subtype (Homeomorph.refl _) fun g => ⟨And.left, fun h =>
      ⟨h, fun m hm => absurd (by rw [← SetLike.mem_coe, Compacts.coe_top]; trivial) hm⟩⟩)⟩

/-- The stage `K = ∅` of the colimit is the single section `s ∘ f`.
Catalogue: qt-def-compactly-supported-sections-of-a-fibration. -/
theorem subsingleton_sectionsSupportedIn_bot {B : TopCat.{0}} (X : RetractiveSpace B)
    {M : Type} [TopologicalSpace M] (f : C(M, B)) :
    Subsingleton ((X.sectionsSupportedIn f).obj ⊥) := by
  constructor
  rintro ⟨_, -, ha⟩ ⟨_, -, hb⟩
  have hm : ∀ m : M, m ∉ (⊥ : Compacts M) := fun m hm => by
    rw [← SetLike.mem_coe, Compacts.coe_bot] at hm; exact hm
  apply Subtype.ext
  exact ContinuousMap.ext fun m => (ha m (hm m)).trans (hb m (hm m)).symm

/-- The family constantly equal to the section has empty support.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
theorem support_sect {M : TopCat.{0}} (E : RetractiveSpace M) (U : Opens M) (T : Type) :
    E.support U (fun q : T × U => E.sect.hom q.2.1) = ∅ := by
  simp only [support, ne_eq, not_true_eq_false, exists_false, Set.ofPred_false, isClosed_empty,
    IsClosed.closure_eq]

/-- The support is closed.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
theorem isClosed_support {M : TopCat.{0}} (E : RetractiveSpace M) (U : Opens M) {T : Type}
    (f : T × U → E.total) : IsClosed (E.support U f) :=
  isClosed_closure

/-- The support lies in every closed set off which the family is trivial.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
theorem support_subset {M : TopCat.{0}} (E : RetractiveSpace M) (U : Opens M) {T : Type}
    (f : T × U → E.total) {K : Set U} (hK : IsClosed K)
    (h : ∀ t, ∀ u ∉ K, f (t, u) = E.sect.hom u) : E.support U f ⊆ K :=
  closure_minimal (fun u ⟨t, ht⟩ => by_contra fun hu => ht (h t u hu)) hK

/-- Over `ℕ`, `Γ(ℕ; ℕ × Bool)` (no support condition) contains the constant section `false`.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
theorem nonempty_sectionSet_false :
    Nonempty {σ : ((trivialBundle natSpace).sectionSet ⊤).obj (op (SimplexCategory.mk 0)) //
      ∀ q, (σ.1 q).2 = false} :=
  ⟨⟨⟨⟨fun q => (q.2.1, false), (continuous_subtype_val.comp continuous_snd).prodMk
    continuous_const⟩, fun _ => rfl⟩, fun _ => rfl⟩⟩

/-- `Γc(∅; E)` has at most one simplex in each degree.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
theorem subsingleton_sectionComplex_bot {M : TopCat.{0}} (E : RetractiveSpace M)
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((E.sectionComplex ⊥).obj n) :=
  ⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun q =>
    absurd q.2.2 (by rw [← SetLike.mem_coe, Opens.coe_bot]; exact fun h => h))⟩

/-- Over `ℕ`, no `0`-simplex of `Γc(ℕ; ℕ × Bool)` is the constant section `false`.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
theorem isEmpty_sectionComplex_false :
    IsEmpty {σ : ((trivialBundle natSpace).sectionComplex ⊤).obj (op (SimplexCategory.mk 0)) //
      ∀ q, (σ.1 q).2 = false} := by
  refine ⟨fun ⟨σ, hσ⟩ => ?_⟩
  have hall : (trivialBundle natSpace).support ⊤ σ.1 = Set.univ := by
    refine Set.eq_univ_of_forall fun u => subset_closure ⟨default, fun h => ?_⟩
    have := congrArg Prod.snd h
    rw [hσ] at this
    exact Bool.false_ne_true this
  have hc := σ.2.2
  rw [hall] at hc
  have hinf : Infinite (⊤ : Opens natSpace) :=
    Infinite.of_injective (fun n : ℕ => (⟨n, by simp⟩ : (⊤ : Opens natSpace)))
      fun a b h => congrArg Subtype.val h
  exact (Set.infinite_univ_iff.2 hinf) (isCompact_iff_finite.1 hc)

/-- Extension `Γc(U; E) → Γc(V; E)` leaves a simplex unchanged over `U`.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
theorem sectionsFunctor_map_of_mem {M : TopCat.{0}} [T2Space M] (E : RetractiveSpace M)
    {U V : Opens M} (i : U ⟶ V) (n : SimplexCategoryᵒᵖ) (σ : (E.sectionComplex U).obj n)
    (q : SimplexCategory.toTop.obj n.unop × V) (h : q.2.1 ∈ U) :
    ((E.sectionsFunctor.map i).app n σ).1 q = σ.1 (q.1, ⟨q.2.1, h⟩) := by
  exact dif_pos h

/-- Extension `Γc(U; E) → Γc(V; E)` is the section `s` off `U`.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
theorem sectionsFunctor_map_of_not_mem {M : TopCat.{0}} [T2Space M] (E : RetractiveSpace M)
    {U V : Opens M} (i : U ⟶ V) (n : SimplexCategoryᵒᵖ) (σ : (E.sectionComplex U).obj n)
    (q : SimplexCategory.toTop.obj n.unop × V) (h : q.2.1 ∉ U) :
    ((E.sectionsFunctor.map i).app n σ).1 q = E.sect.hom q.2.1 := by
  exact dif_neg h

/-- Gluing `Γc(U; E) × Γc(U'; E) → Γc(V; E)` is the first factor over `U`.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
theorem sectionsMul_of_mem_left {M : TopCat.{0}} [T2Space M] (E : RetractiveSpace M)
    {U U' V : Opens M} (hd : Disjoint U U') (hV : U ⊔ U' ≤ V) (n : SimplexCategoryᵒᵖ)
    (σ : (E.sectionComplex U).obj n) (σ' : (E.sectionComplex U').obj n)
    (q : SimplexCategory.toTop.obj n.unop × V) (h : q.2.1 ∈ U) :
    ((E.sectionsMul hd hV).app n
      ((σ, σ') : (E.sectionComplex U ⊗ E.sectionComplex U').obj n)).1 q =
      σ.1 (q.1, ⟨q.2.1, h⟩) :=
  dif_pos h

/-- Gluing `Γc(U; E) × Γc(U'; E) → Γc(V; E)` is the second factor over `U'`.
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
theorem sectionsMul_of_mem_right {M : TopCat.{0}} [T2Space M] (E : RetractiveSpace M)
    {U U' V : Opens M} (hd : Disjoint U U') (hV : U ⊔ U' ≤ V) (n : SimplexCategoryᵒᵖ)
    (σ : (E.sectionComplex U).obj n) (σ' : (E.sectionComplex U').obj n)
    (q : SimplexCategory.toTop.obj n.unop × V) (h : q.2.1 ∈ U') :
    ((E.sectionsMul hd hV).app n
      ((σ, σ') : (E.sectionComplex U ⊗ E.sectionComplex U').obj n)).1 q =
      σ'.1 (q.1, ⟨q.2.1, h⟩) :=
  (dif_neg fun h' => Set.disjoint_left.1 (Opens.coe_disjoint.2 hd) h' h).trans (dif_pos h)

/-- The empty open set is a (`0`-fold) disjoint union of disks.
Catalogue: qt-def-the-e-m-algebra-e-associated-to-a-serre-fibration-with-secti. -/
theorem isDiskUnion_bot {M : TopCat.{0}} (m : ℕ) :
    Opens.IsDiskUnion (M := M) m ⊥ := by
  have : IsEmpty (⊥ : Opens M) :=
    ⟨fun x => absurd x.2 (by rw [← SetLike.mem_coe, Opens.coe_bot]; exact fun h => h)⟩
  exact ⟨0, ⟨⟨Equiv.equivOfIsEmpty _ _, continuous_of_const (fun x => isEmptyElim x),
    continuous_of_const (fun x => isEmptyElim x)⟩⟩⟩

/-- `E^!` on the empty disk union has at most one simplex in each degree (it is the unit).
Catalogue: qt-def-the-e-m-algebra-e-associated-to-a-serre-fibration-with-secti. -/
theorem subsingleton_diskSectionsFunctor_bot {M : TopCat.{0}} [T2Space M] (E : RetractiveSpace M)
    (m : ℕ) (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((E.diskSectionsFunctor m).obj ⟨⊥, isDiskUnion_bot m⟩).obj n) :=
  subsingleton_sectionComplex_bot E n

/-- The point is not a disjoint union of lines (`IsDiskUnion` excludes something).
Catalogue: qt-def-the-e-m-algebra-e-associated-to-a-serre-fibration-with-secti. -/
theorem not_isDiskUnion_top_pt : ¬ Opens.IsDiskUnion 1 (⊤ : Opens pt) := by
  rintro ⟨k, ⟨e⟩⟩
  cases k with
  | zero => exact (e ⟨PUnit.unit, trivial⟩).1.elim0
  | succ k =>
    have h := e.symm.injective (a₁ := (0, fun _ => 0)) (a₂ := (0, fun _ => 1))
      (Subtype.ext (Subsingleton.elim (α := PUnit) _ _))
    exact zero_ne_one (α := ℝ) (congrFun (congrArg Prod.snd h) 0)

/-- `ℝᵐ` itself is a (one-disk) disk union of dimension `m`.
Catalogue: qt-def-the-e-m-algebra-e-associated-to-a-serre-fibration-with-secti. -/
theorem isDiskUnion_top_euclidean (m : ℕ) : Opens.IsDiskUnion m (⊤ : Opens (Fin m → ℝ)) :=
  ⟨1, ⟨(Homeomorph.Set.univ (Fin m → ℝ)).trans ((Homeomorph.punitProd _).symm.trans
    ((Homeomorph.homeomorphOfUnique PUnit.{1} (Fin 1)).prodCongr (Homeomorph.refl _)))⟩⟩

/-- A `0`-simplex of `Γ(ℕ; ℕ × Bool)` lies over its point `u`, so none sits over `0` at every
point: the constant map to `(0, true)` maps into `E|_U` but is not a section over `U`. (On a
one-point `U` the two notions agree; the discrete `ℕ` separates them.)
Catalogue: qt-def-support-of-a-section-of-a-serre-fibration-sections-and-compa. -/
theorem isEmpty_sectionSet_fst_zero :
    IsEmpty {σ : ((mk' (B := TopCat.of ℕ) (E := TopCat.of (ℕ × Bool))
      (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)
      (TopCat.ofHom ⟨fun m => (m, true), continuous_id.prodMk continuous_const⟩)
      (by ext; rfl)).sectionSet ⊤).obj (Opposite.op (SimplexCategory.mk 0)) //
        ∀ q, (σ.1 q).1 = 0} := by
  refine ⟨fun ⟨σ, hσ⟩ => ?_⟩
  have h1 : (σ.1 (default, ⟨1, by simp⟩)).1 = 1 := σ.2 _
  rw [hσ] at h1
  exact zero_ne_one h1

end RetractiveSpace.Sanity

end
