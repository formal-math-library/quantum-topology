import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.SymmetricMonoidal
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Sanity
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Hybrid.Sanity
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Monoidal.Sanity
import Canon.AlgebraicTopology.Quasicategory.CommMon

universe u

open CategoryTheory Limits Opposite Simplicial SimplexCategory FinBasedSet Topology

noncomputable section

namespace CategoryTheory.NFoldSimplicialObject

variable {n : ℕ}

/-- `γ₂ : ⟨3⟩ → ⟨1⟩` (0-based `β = 1`) sends `2` to `1` and `1`, `3` to the basepoint. -/
theorem segalMorphism_three_one :
    (segalMorphism 3 1).hom.toFun (some (1 : Fin 3)) = some (0 : Fin 1) ∧
      (segalMorphism 3 1).hom.toFun (some (2 : Fin 3)) = none ∧
      (segalMorphism 3 1).hom.toFun (some (0 : Fin 3)) = none := by
  decide

/-- `γ_β` has the same underlying map `Option (Fin m) → Option (Fin 1)` as the Grady–Pavlov
`δ_β = FinPointed.proj m β` on the skeletal Γ of
`Canon.AlgebraicTopology.SimplicialSpace.GammaSegal`. -/
theorem segalMorphism_toFun_eq_proj (m : ℕ) (β : Fin m) :
    (segalMorphism m β).hom.toFun = (FinPointed.proj m β).hom.toFun := by
  funext x
  rcases x with _ | j
  · rfl
  · change (if some j = some β then some 0 else none) = if j = β then some 0 else none
    simp only [Option.some_inj]

/-- `γ_β` is the inert map `FinBasedSet.rho m β` (`ρ^β`, ht-def-e-monoid) of
`Canon.AlgebraicTopology.Quasicategory.CommMon`, defined on the skeleton `FinBasedSet.Skel`. -/
theorem rho_hom_eq_segalMorphism (m : ℕ) (β : Fin m) :
    (FinBasedSet.rho m β).hom = segalMorphism m β := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
  rcases x with _ | j
  · rfl
  · change (if j = β then some 0 else none) = if some j = some β then some 0 else none
    simp only [Option.some_inj]

/-- `f` sends the edge `g_β : [1] → [m]` to the Segal morphism `γ_β`. -/
theorem ofSimplexOp_map_mkOfSucc (m : ℕ) (β : Fin m) :
    ofSimplexOp.map (mkOfSucc β).op = segalMorphism m β := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun (x : Option (Fin m)) => ?_))
  change SimplexCategory.edgePullback (Hom.toOrderHom (mkOfSucc β)) x =
    if x = some β then some 0 else none
  rcases x with _ | j
  · rfl
  · have h0 : ∀ k : Fin 1, (mkOfSucc β).toOrderHom k.castSucc = β.castSucc ∧
        (mkOfSucc β).toOrderHom k.succ = β.succ := fun k => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact ⟨rfl, rfl⟩
    have hP : (∃ k : Fin 1, (mkOfSucc β).toOrderHom k.castSucc ≤ j.castSucc ∧
        j.castSucc < (mkOfSucc β).toOrderHom k.succ) ↔ j = β := by
      simp only [h0, exists_const]
      rw [Fin.le_iff_val_le_val, Fin.lt_def, Fin.ext_iff]
      simp only [Fin.val_castSucc, Fin.val_succ]
      omega
    simp only [SimplexCategory.edgePullback, Option.bind_some]
    by_cases hj : j = β
    · rw [dif_pos (hP.2 hj), if_pos (congrArg some hj)]
      exact congrArg some (Subsingleton.elim _ _)
    · rw [dif_neg (mt hP.1 hj), if_neg (mt Option.some_inj.1 hj)]

/-- `f` sends the inner face `d¹ : [1] → [2]` (composition) to the fold `⟨2⟩ → ⟨1⟩`, both
elements to `1`; the source's printed formula `min{i : φ(i) = j}` would send `1` to the
basepoint. -/
theorem ofSimplexOp_map_δ_one :
    (ofSimplexOp.map (δ (1 : Fin 3)).op).hom.toFun (some (0 : Fin 2)) = some (0 : Fin 1) ∧
      (ofSimplexOp.map (δ (1 : Fin 3)).op).hom.toFun (some (1 : Fin 2)) = some (0 : Fin 1) := by
  have key : ∀ j : Fin 2,
      SimplexCategory.edgePullback (Hom.toOrderHom (δ (1 : Fin 3))) (some j) = some 0 := by
    intro j
    simp only [SimplexCategory.edgePullback, Option.bind_some]
    rw [dif_pos ⟨0, by fin_cases j <;> decide⟩]
    exact congrArg some (Subsingleton.elim _ _)
  exact ⟨key 0, key 1⟩

/-- The surjection `[m] → [1]` whose first vertex sent to `1` is `j + 1`. -/
def edgeSurjection {X : SimplexCategory} (j : Fin X.len) :
    {g : X ⟶ ⦋1⦌ // Function.Surjective g.toOrderHom} :=
  ⟨Hom.mk ⟨fun i => if j.castSucc < i then 1 else 0, fun a b hab => by
    dsimp only
    split_ifs with ha hb hb
    · exact le_rfl
    · exact absurd (ha.trans_le hab) hb
    · exact Fin.zero_le _
    · exact le_rfl⟩, fun y => by
    fin_cases y
    · exact ⟨0, (if_neg (Fin.not_lt_zero j.castSucc) :
        (if j.castSucc < 0 then (1 : Fin 2) else 0) = 0)⟩
    · exact ⟨Fin.last _, (if_pos (Fin.castSucc_lt_last j) :
        (if j.castSucc < Fin.last _ then (1 : Fin 2) else 0) = 1)⟩⟩

/-- `edgeSurjection j` sends `i` to `1` exactly when `i` lies after the edge `j`. -/
theorem edgeSurjection_apply {X : SimplexCategory} (j : Fin X.len) (i : Fin (X.len + 1)) :
    (edgeSurjection j).1.toOrderHom i = 1 ↔ j.castSucc < i := by
  change (if j.castSucc < i then (1 : Fin 2) else 0) = 1 ↔ _
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Edges of `[m]`, with a basepoint, are in bijection with surjections `[m] → [1]`, with a
basepoint. -/
theorem edgeSurjection_bijective (X : SimplexCategory) :
    Function.Bijective (Option.map (edgeSurjection (X := X))) := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · rcases x with _ | a <;> rcases y with _ | b
    · rfl
    · exact absurd hxy (by simp only [Option.map_none, Option.map_some, reduceCtorEq,
        not_false_eq_true])
    · exact absurd hxy (by simp only [Option.map_none, Option.map_some, reduceCtorEq,
        not_false_eq_true])
    · have hab := congrArg Subtype.val (Option.some_inj.1 hxy)
      refine congrArg some (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_))
      · have := (edgeSurjection_apply b a.castSucc).2 (Fin.castSucc_lt_castSucc_iff.2 h)
        rw [← hab, edgeSurjection_apply] at this
        exact lt_irrefl _ this
      · have := (edgeSurjection_apply a b.castSucc).2 (Fin.castSucc_lt_castSucc_iff.2 h)
        rw [hab, edgeSurjection_apply] at this
        exact lt_irrefl _ this
  · rcases y with _ | ⟨g, hg⟩
    · exact ⟨none, rfl⟩
    have hS : ∃ i, g.toOrderHom i = 1 := hg 1
    have hle : ∀ i, g.toOrderHom i = 1 ↔ Fin.find _ hS ≤ i := fun i =>
      ⟨fun h => Fin.find_le_of_pos hS h, fun h => by
        have := g.toOrderHom.monotone h
        rw [Fin.find_spec hS] at this
        exact le_antisymm (Fin.le_last _) this⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin X.len, Fin.succ j = Fin.find _ hS := by
      refine Fin.exists_succ_eq.2 fun h0 => ?_
      obtain ⟨i, hi⟩ := hg 0
      have := (hle i).2 (h0 ▸ Fin.zero_le i)
      rw [hi] at this
      exact absurd this (by decide)
    refine ⟨some j, congrArg some (Subtype.ext (Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      ?_))))⟩
    have key : (edgeSurjection j).1.toOrderHom i = 1 ↔ g.toOrderHom i = 1 := by
      rw [edgeSurjection_apply, hle, ← hj, Fin.castSucc_lt_iff_succ_le]
    revert key
    generalize (edgeSurjection j).1.toOrderHom i = a
    generalize g.toOrderHom i = b
    fin_cases a <;> fin_cases b <;> decide

/-- Two elements of `Fin 2` agree when they are `1` together. -/
theorem fin_two_ext : ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b := by decide

/-- The component `⟨m⟩ ≅ Δ[1]_m/∂` of the comparison, edge `j` to `edgeSurjection j`. -/
def ofSimplexOpIsoComponent (X : SimplexCategoryᵒᵖ) :
    ofSimplexOp.obj X ≅ SimplexCategory.intervalModBoundary.obj X :=
  let e := Equiv.ofBijective _ (edgeSurjection_bijective X.unop)
  { hom := ObjectProperty.homMk ⟨e, rfl⟩
    inv := ObjectProperty.homMk ⟨e.symm, e.symm_apply_eq.2 rfl⟩
    hom_inv_id := InducedCategory.hom_ext (Pointed.Hom.ext (funext e.symm_apply_apply))
    inv_hom_id := InducedCategory.hom_ext (Pointed.Hom.ext (funext e.apply_symm_apply)) }

/-- The components `edgeSurjection` are natural: `φ̃` of an edge is the edge of the composite
surjection, and there is none exactly when the composite is not surjective. -/
theorem ofSimplexOp_naturality {X Y : SimplexCategoryᵒᵖ} (f : X ⟶ Y)
    (x : Option (Fin X.unop.len)) :
    Option.map edgeSurjection (edgePullback f.unop.toOrderHom x) =
      intervalModBoundaryMap f.unop (Option.map edgeSurjection x) := by
  rcases x with _ | j
  · rfl
  set φ := f.unop.toOrderHom
  have hcomp : ∀ i, (f.unop ≫ (edgeSurjection j).1).toOrderHom i = 1 ↔ j.castSucc < φ i :=
    fun i => by rw [comp_toOrderHom]; exact edgeSurjection_apply j (φ i)
  simp only [edgePullback, intervalModBoundaryMap, Option.bind_some, Option.map_some]
  by_cases hE : ∃ k : Fin Y.unop.len, φ k.castSucc ≤ j.castSucc ∧ j.castSucc < φ k.succ
  · rw [dif_pos hE]
    have hk := Fin.find_spec hE
    set k := Fin.find _ hE
    have hS : Function.Surjective (f.unop ≫ (edgeSurjection j).1).toOrderHom := fun y => by
      fin_cases y
      · refine ⟨k.castSucc, fin_two_ext _ _ ⟨fun h => ?_, fun h => absurd h (by decide)⟩⟩
        exact absurd (hk.1.trans_lt ((hcomp _).1 h)) (lt_irrefl _)
      · exact ⟨k.succ, (hcomp _).2 hk.2⟩
    rw [dif_pos hS, Option.map_some]
    refine congrArg some (Subtype.ext (Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      fin_two_ext _ _ ?_))))
    rw [edgeSurjection_apply, hcomp]
    exact ⟨fun hi => hk.2.trans_le (φ.monotone (Fin.castSucc_lt_iff_succ_le.1 hi)),
      fun hi => lt_of_not_ge fun hle => absurd (hi.trans_le ((φ.monotone hle).trans hk.1))
        (lt_irrefl _)⟩
  · rw [dif_neg hE, dif_neg]
    · rfl
    intro hS
    obtain ⟨i₀, hi₀⟩ := hS 0
    have h₀ : φ i₀ ≤ j.castSucc := not_lt.1 fun h => absurd ((hcomp i₀).2 h ▸ hi₀) (by decide)
    have hS' : ∃ w, j.castSucc < φ w := ⟨_, (hcomp _).1 (hS 1).choose_spec⟩
    obtain ⟨k, hk⟩ : ∃ k, Fin.succ k = Fin.find _ hS' := by
      refine Fin.exists_succ_eq.2 fun h0 => ?_
      have h3 := Fin.find_spec hS'
      rw [h0] at h3
      exact absurd (h3.trans_le ((φ.monotone (Fin.zero_le _)).trans h₀)) (lt_irrefl _)
    refine hE ⟨k, not_lt.1 (Fin.find_min hS' ?_), ?_⟩
    · rw [← hk]; exact Fin.castSucc_lt_succ
    · rw [hk]; exact Fin.find_spec hS'

/-- `f : Δᵒᵖ → Γ` is Segal's functor `Δ[1]/∂Δ[1]` (`SimplexCategory.intervalModBoundary`,
`Canon.AlgebraicTopology.Theta.Basic`): the edge `j` of `[m]` corresponds to the surjection
`[m] → [1]` whose first vertex sent to `1` is `j + 1`. -/
theorem nonempty_ofSimplexOp_iso_intervalModBoundary :
    Nonempty (FinBasedSet.ofSimplexOp ≅ SimplexCategory.intervalModBoundary) :=
  ⟨NatIso.ofComponents ofSimplexOpIsoComponent fun {_ _} f =>
    InducedCategory.hom_ext (Pointed.Hom.ext (funext (ofSimplexOp_naturality f)))⟩

/-- The constant Γ-object at the empty n-fold simplicial space. -/
def emptyGamma (n : ℕ) : FinBasedSet ⥤ NFoldSimplicialObject n DeltaGenerated.{0} :=
  (Functor.const _).obj ((Functor.const _).obj (TopCat.toDeltaGenerated.obj (TopCat.of PEmpty)))

/-- `1 → X → 1` is the identity: the unit is a section of the augmentation `A(⟨1⟩ → ⟨0⟩)`. -/
theorem monoidalUnit_comp_augmentation
    (A : FinBasedSet ⥤ NFoldSimplicialObject n DeltaGenerated.{u}) :
    monoidalUnit A ≫ A.map (ObjectProperty.homMk ⟨fun _ => none, rfl⟩ : plus 1 ⟶ plus 0) =
      𝟙 _ := by
  rw [monoidalUnit, ← A.map_comp, ← A.map_id]
  congr 1
  exact InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
    rcases x with _ | i
    · rfl
    · exact i.elim0))

/-- A map to a one-point type is bijective exactly when its source has one point. -/
theorem bijective_iff_of_subsingleton {α δ : Type*} [Subsingleton δ] [Nonempty δ] (h : α → δ) :
    Function.Bijective h ↔ Subsingleton α ∧ Nonempty α :=
  ⟨fun hb => ⟨⟨fun _ _ => hb.1 (Subsingleton.elim _ _)⟩,
    (hb.2 (Classical.arbitrary δ)).elim fun a _ => ⟨a⟩⟩,
   fun ⟨_, ⟨a⟩⟩ => ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨a, Subsingleton.elim _ _⟩⟩⟩

/-- A terminal Delta-generated space has exactly one point. -/
theorem subsingleton_of_isTerminal {T : DeltaGenerated.{u}} (hT : IsTerminal T) :
    Subsingleton T ∧ Nonempty T := by
  refine ⟨⟨fun a b => ?_⟩, ⟨(hT.from (DeltaGenerated.of PUnit.{u + 1})).hom.hom PUnit.unit⟩⟩
  have := hT.hom_ext (ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const T a)) : T ⟶ T)
    (ObjectProperty.homMk (TopCat.ofHom (ContinuousMap.const T b)))
  exact congrArg (fun f : T ⟶ T => f.hom.hom a) this

/-- A map to a terminal space is a weak homotopy equivalence exactly when its source has one path
component and trivial homotopy groups at every point, whichever terminal space is the target. -/
theorem weakHomotopyEquivalences_iff_of_isTerminal {X T : DeltaGenerated.{u}} (hT : IsTerminal T)
    (f : X ⟶ T) : DeltaGenerated.weakHomotopyEquivalences f ↔
      (Subsingleton (ZerothHomotopy X) ∧ Nonempty (ZerothHomotopy X)) ∧
        ∀ (k : ℕ) (x : X), Subsingleton (π_ k X x) ∧ Nonempty (π_ k X x) := by
  obtain ⟨_, ⟨t⟩⟩ := subsingleton_of_isTerminal hT
  have h0 : Subsingleton (ZerothHomotopy T) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => congrArg _ (Subsingleton.elim _ _)⟩
  have h1 : ∀ (k : ℕ) (y : T), Subsingleton (π_ k T y) := fun _ _ =>
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => congrArg _
      (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩
  have h2 : ∀ (k : ℕ) (y : T), Nonempty (π_ k T y) := fun _ _ => ⟨⟦GenLoop.const⟧⟩
  have h3 : Nonempty (ZerothHomotopy T) := ⟨ZerothHomotopy.mk t⟩
  refine and_congr (bijective_iff_of_subsingleton _) (forall_congr' fun k => forall_congr' fun x =>
    ?_)
  have := h1 k (f.hom.hom x); have := h2 k (f.hom.hom x)
  exact bijective_iff_of_subsingleton _

/-- Truncating a symmetric monoidal structure at any `k` gives a k-monoidal structure
(Definition 3.25). -/
theorem SymmetricMonoidalStructure.nonempty_kMonoidalStructure
    {X : NFoldSimplicialObject n DeltaGenerated.{u}} (S : SymmetricMonoidalStructure X) (k : ℕ) :
    Nonempty (KMonoidalStructure k X) :=
  ⟨{ delooping := fun i => S.delooping i.val
     basepoint := fun i => S.basepoint i.val
     isMonoidal := fun i => S.isMonoidal i.val
     loopingIso := fun _ => S.loopingIso
     loopingIsoSucc := fun i _ => S.loopingIsoSucc i }⟩

/-- A symmetric monoidal structure on `X` makes `X` monoidal: `X ≃ Ω X^(1)` with `X^(1)` a
monoidal complete delooping (Definition 3.14). -/
theorem SymmetricMonoidalStructure.exists_monoidalCompleteDelooping
    {X : NFoldSimplicialObject n DeltaGenerated.{u}} (S : SymmetricMonoidalStructure X) :
    ∃ (Y : NFoldSimplicialObject (n + 1) DeltaGenerated.{u}) (y : Y.obj fun _ => op ⦋0⦌),
      IsMonoidalCompleteDelooping Y y ∧ Nonempty ((levelwiseWeakEquivalences n).Q.obj X ≅
        (levelwiseWeakEquivalences n).Q.obj (looping Y y)) :=
  ⟨S.delooping 0, S.basepoint 0, S.isMonoidal 0, ⟨S.loopingIso⟩⟩

/-- Nonemptiness of `X_{0,…,0}`, as a functor to the poset `Prop`. -/
def nonemptyZeroFunctor (n : ℕ) : NFoldSimplicialObject n DeltaGenerated.{u} ⥤ Prop where
  obj X := Nonempty (X.obj fun _ => op ⦋0⦌)
  map f := homOfLE fun ⟨x⟩ => ⟨(f.app _).hom.hom x⟩

/-- Levelwise weak equivalences preserve nonemptiness of `X_{0,…,0}`, as `π₀` is bijective
there, so `nonemptyZeroFunctor` lifts through `Ho`. -/
theorem isInvertedBy_nonemptyZeroFunctor (n : ℕ) :
    (levelwiseWeakEquivalences.{u} n).IsInvertedBy (nonemptyZeroFunctor n) := fun X Y f hf => by
  refine ⟨homOfLE fun ⟨y⟩ => ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨x, -⟩ := (hf fun _ => op ⦋0⦌).1.2 (ZerothHomotopy.mk y)
  exact Quot.ind (β := fun _ => Nonempty (X.obj fun _ => op ⦋0⦌)) (fun a => ⟨a⟩) x

/-- Degenerate: an n-fold simplicial space with `X_{0,…,0} = ∅` has no symmetric monoidal
structure, since `X ≃ Ω_* X^(1)` in `Ho` and `Ω_* X^(1)` contains the identity loop `1_*`. -/
theorem SymmetricMonoidalStructure.isEmpty_of_isEmpty
    {X : NFoldSimplicialObject n DeltaGenerated.{u}} (hX : IsEmpty (X.obj fun _ => op ⦋0⦌)) :
    IsEmpty (SymmetricMonoidalStructure X) := by
  refine ⟨fun S => ?_⟩
  let W := levelwiseWeakEquivalences.{u} n
  let F := Localization.lift (nonemptyZeroFunctor n) (isInvertedBy_nonemptyZeroFunctor n) W.Q
  let e : F.obj (W.Q.obj X) ≅ (nonemptyZeroFunctor n).obj X :=
    (Localization.fac _ (isInvertedBy_nonemptyZeroFunctor n) W.Q).app X
  let e' : F.obj (W.Q.obj (looping (S.delooping 0) (S.basepoint 0))) ≅
      (nonemptyZeroFunctor n).obj (looping (S.delooping 0) (S.basepoint 0)) :=
    (Localization.fac _ (isInvertedBy_nonemptyZeroFunctor n) W.Q).app _
  have h := leOfHom (e'.inv ≫ F.map S.loopingIso.inv ≫ e.hom)
    ⟨idLoop (S.delooping 0) (S.basepoint 0)⟩
  exact hX.elim h.some

/-- The point carries a symmetric monoidal structure, every delooping `X^(i+1)` the point
`ptN (n+i+1)` (complete, so hybrid) and every `* ≃ Ω_* *` in `Ho`. -/
theorem nonempty_symmetricMonoidalStructure_ptN (n : ℕ) :
    Nonempty (SymmetricMonoidalStructure (MonoidalSanity.ptN n)) :=
  ⟨{ delooping := fun i => MonoidalSanity.ptN (n + i + 1)
     basepoint := fun _ => PUnit.unit
     isMonoidal := fun _ =>
       ⟨⟨MonoidalSanity.isSegalSpace_ptN _, fun p _ =>
          ((HybridSanity.isCompleteSegalSpace_iff_satisfiesCSS _).1
            (NFoldSegalSanity.isCompleteSegalSpace_ptN _)).2 p,
         fun _ _ _ => ⟨fun _ _ _ => inferInstanceAs (IsIso (𝟙 MonoidalSanity.pt)),
           fun _ => inferInstanceAs (DiscreteTopology PUnit)⟩⟩,
        MonoidalSanity.isConnectedSegalSpace_ptN _⟩
     loopingIso := (Localization.isoOfHom (levelwiseWeakEquivalences n).Q
       (levelwiseWeakEquivalences n) (MonoidalSanity.toPtN n (looping (MonoidalSanity.ptN _)
         PUnit.unit)) (fun k => MonoidalSanity.looping_ptN n k)).symm
     loopingIsoSucc := fun i => (Localization.isoOfHom (levelwiseWeakEquivalences _).Q
       (levelwiseWeakEquivalences _) (MonoidalSanity.toPtN _ (looping (MonoidalSanity.ptN _)
         PUnit.unit)) (fun k => MonoidalSanity.looping_ptN (n + i + 1) k)).symm }⟩

/-- Degenerate: the point `ptN 2` (the trivial symmetric monoidal (∞,2)-category) with every
delooping `X^(i+1)` the point `ptN (2 + i + 1)` — complete, hence `i`-hybrid, connected at its
one object — and every `* ≃ Ω_* *` the inverse of the map to the point, a levelwise weak
equivalence (`MonoidalSanity.looping_ptN`). -/
def pointSymmetricMonoidal : SymmetricMonoidalStructure (MonoidalSanity.ptN 2) where
  delooping i := MonoidalSanity.ptN (2 + i + 1)
  basepoint _ := PUnit.unit
  isMonoidal _ :=
    ⟨⟨MonoidalSanity.isSegalSpace_ptN _, fun p _ =>
        ((HybridSanity.isCompleteSegalSpace_iff_satisfiesCSS _).1
          (NFoldSegalSanity.isCompleteSegalSpace_ptN _)).2 p,
       fun _ _ _ => ⟨fun _ _ _ => inferInstanceAs (IsIso (𝟙 MonoidalSanity.pt)),
         fun _ => inferInstanceAs (DiscreteTopology PUnit)⟩⟩,
      MonoidalSanity.isConnectedSegalSpace_ptN _⟩
  loopingIso := (Localization.isoOfHom (levelwiseWeakEquivalences 2).Q
    (levelwiseWeakEquivalences 2) (MonoidalSanity.toPtN 2 (looping (MonoidalSanity.ptN _)
      PUnit.unit)) (fun k => MonoidalSanity.looping_ptN 2 k)).symm
  loopingIsoSucc i := (Localization.isoOfHom (levelwiseWeakEquivalences _).Q
    (levelwiseWeakEquivalences _) (MonoidalSanity.toPtN _ (looping (MonoidalSanity.ptN _)
      PUnit.unit)) (fun k => MonoidalSanity.looping_ptN (2 + i + 1) k)).symm

/-- Test (degeneracy): the carrier `ptN 2` of `pointSymmetricMonoidal` has one point in every
level, so the model is the point and not a genuine symmetric monoidal (∞,2)-category. -/
theorem subsingleton_ptN_two (k : Fin 2 → SimplexCategoryᵒᵖ) :
    Subsingleton ((MonoidalSanity.ptN 2).obj k) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The first delooping of `pointSymmetricMonoidal` is the point as a 3-fold space. -/
theorem pointSymmetricMonoidal_delooping_zero :
    pointSymmetricMonoidal.delooping 0 = MonoidalSanity.ptN (2 + 0 + 1) := rfl

namespace EMTowerPrep

open unitInterval

/-- The constant sequences `[c] → M`. -/
def constSub (c : ℕ) (M : Type) [AddCommGroup M] : AddSubgroup (Fin (c + 1) → M) where
  carrier := {f | ∀ a b, f a = f b}
  add_mem' {f g} hf hg a b := by simp only [Pi.add_apply, hf a b, hg a b]
  zero_mem' _ _ := rfl
  neg_mem' {f} hf a b := by simp only [Pi.neg_apply, hf a b]

/-- `f ↦ g ∘ f ∘ θ` on sequences. -/
def barHom {c c' : ℕ} (θ : Fin (c' + 1) → Fin (c + 1)) {M M' : Type} [AddCommGroup M]
    [AddCommGroup M'] (g : M →+ M') : (Fin (c + 1) → M) →+ (Fin (c' + 1) → M') where
  toFun f a := g (f (θ a))
  map_zero' := funext fun _ => g.map_zero
  map_add' _ _ := funext fun _ => g.map_add _ _

/-- The induced map of bar constructions. -/
def barMap {c c' : ℕ} (θ : Fin (c' + 1) → Fin (c + 1)) {M M' : Type} [AddCommGroup M]
    [AddCommGroup M'] (g : M →+ M') :
    ((Fin (c + 1) → M) ⧸ constSub c M) →+ ((Fin (c' + 1) → M') ⧸ constSub c' M') :=
  QuotientAddGroup.map _ _ (barHom θ g) fun _ hf _ _ => congrArg g (hf _ _)

/-- The bar construction `([c], M) ↦ (Fin (c + 1) → M) ⧸ constants`, `B(M)_c ≅ M^c`. -/
def bar : SimplexCategoryᵒᵖ × AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} where
  obj x := AddCommGrpCat.of ((Fin (x.1.unop.len + 1) → x.2) ⧸ constSub x.1.unop.len x.2)
  map φ := AddCommGrpCat.ofHom (barMap φ.1.unop.toOrderHom φ.2.hom)
  map_id _ := AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ rfl)
  map_comp _ _ := AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ rfl)

/-- Dropping the first coordinate. -/
def tailF (N : ℕ) : (Fin (N + 1) → SimplexCategoryᵒᵖ) ⥤ (Fin N → SimplexCategoryᵒᵖ) :=
  Functor.pi' fun j => Pi.eval _ j.succ

/-- The iterated bar construction `B^N A` as an N-fold simplicial abelian group. -/
def T (A : Type) [AddCommGroup A] (N : ℕ) : (Fin N → SimplexCategoryᵒᵖ) ⥤ AddCommGrpCat.{0} :=
  match N with
  | 0 => (Functor.const _).obj (AddCommGrpCat.of A)
  | N + 1 => Functor.prod' (Pi.eval _ 0) (tailF N ⋙ T A N) ⋙ bar

/-- Two sequences have the same class iff their difference is constant. -/
theorem mk_eq_mk_iff {c : ℕ} {M : Type} [AddCommGroup M] (f g : Fin (c + 1) → M) :
    (QuotientAddGroup.mk f : (Fin (c + 1) → M) ⧸ constSub c M) = QuotientAddGroup.mk g ↔
      ∀ a b, -f a + g a = -f b + g b :=
  QuotientAddGroup.eq

/-- `B(M)_c` is a point when `c = 0` or `M` is a point. -/
theorem subsingleton_bar {c : ℕ} {M : Type} [AddCommGroup M] (h : c = 0 ∨ Subsingleton M) :
    Subsingleton ((Fin (c + 1) → M) ⧸ constSub c M) := by
  refine ⟨fun q q' => ?_⟩
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q'
  refine (mk_eq_mk_iff f g).2 fun a b => ?_
  rcases h with rfl | h
  · rw [show a = b from Fin.ext (by have := a.isLt; have := b.isLt; omega)]
  · exact Subsingleton.elim _ _

/-- `B^N A` is a point at every multi-index with a coordinate `[0]`. -/
theorem subsingleton_T (A : Type) [AddCommGroup A] (N : ℕ) :
    ∀ (k : Fin N → SimplexCategoryᵒᵖ) (j : Fin N), (k j).unop.len = 0 →
      Subsingleton ((T A N).obj k) := by
  induction N with
  | zero => exact fun _ j => j.elim0
  | succ N ih =>
    intro k j hj
    refine Fin.cases (fun hj => ?_) (fun j hj => ?_) j hj
    · exact subsingleton_bar (M := (T A N).obj ((tailF N).obj k)) (Or.inl hj)
    · exact subsingleton_bar (c := (k 0).unop.len) (M := (T A N).obj ((tailF N).obj k))
        (Or.inr (ih _ j hj))

/-- The Segal condition for a simplicial abelian group: a point in degree `0`, and the spine
maps `S_{n+1} → (S_1)^{n+1}` bijective. -/
def GSegal (S : SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{0}) : Prop :=
  Subsingleton (S.obj (op ⦋0⦌)) ∧ ∀ n : ℕ, Function.Bijective
    fun (s : S.obj (op ⦋n + 1⦌)) (i : Fin (n + 1)) => (S.map (mkOfSucc i).op).hom s

/-- Applying `B(-)_c` levelwise preserves the group Segal condition. -/
theorem gSegal_bar_const (c : SimplexCategoryᵒᵖ) (S : SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{0})
    (h : GSegal S) : GSegal (Functor.prod' ((Functor.const _).obj c) S ⋙ bar) := by
  have h0 := h.1
  refine ⟨subsingleton_bar (M := S.obj (op ⦋0⦌)) (Or.inr h0), fun n => ⟨fun q q' e => ?_,
    fun e => ?_⟩⟩
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨f', rfl⟩ := QuotientAddGroup.mk_surjective q'
    refine (mk_eq_mk_iff f f').2 fun a b => (h.2 n).1 (funext fun i => ?_)
    have e' := (mk_eq_mk_iff _ _).1 (congrFun e i) a b
    change (S.map (mkOfSucc i).op).hom (-f a + f' a) = (S.map (mkOfSucc i).op).hom (-f b + f' b)
    rw [map_add, map_neg, map_add, map_neg]
    exact e'
  · choose r hr using fun i => QuotientAddGroup.mk_surjective (e i)
    choose f hf using fun a => (h.2 n).2 (fun i => r i a)
    refine ⟨QuotientAddGroup.mk f, funext fun i => ?_⟩
    rw [← hr i]
    exact congrArg QuotientAddGroup.mk (funext fun a => congrFun (hf a) i)

/-- The bar construction `[c] ↦ B(M)_c` satisfies the group Segal condition. -/
theorem gSegal_bar_fst (M : AddCommGrpCat.{0}) :
    GSegal (Functor.prod' (𝟭 _) ((Functor.const _).obj M) ⋙ bar) := by
  refine ⟨subsingleton_bar (c := 0) (M := M) (Or.inl rfl), fun n => ⟨fun q q' e => ?_,
    fun e => ?_⟩⟩
  · obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨f', rfl⟩ := QuotientAddGroup.mk_surjective q'
    have hd : ∀ i : Fin (n + 1), -f i.castSucc + f' i.castSucc = -f i.succ + f' i.succ := by
      intro i
      have e' := (mk_eq_mk_iff _ _).1 (congrFun e i) 0 1
      change -f ((mkOfSucc i).toOrderHom 0) + f' ((mkOfSucc i).toOrderHom 0) =
        -f ((mkOfSucc i).toOrderHom 1) + f' ((mkOfSucc i).toOrderHom 1) at e'
      rwa [mkOfSucc_homToOrderHom_zero, mkOfSucc_homToOrderHom_one] at e'
    have hc : ∀ a : Fin (n + 2), -f a + f' a = -f 0 + f' 0 := fun a => by
      induction a using Fin.induction with
      | zero => rfl
      | succ i ih => exact (hd i).symm.trans ih
    exact (mk_eq_mk_iff f f').2 fun a b => (hc a).trans (hc b).symm
  · have hs : ∀ i, ∃ g : Fin 2 → M,
        (QuotientAddGroup.mk g : (Fin 2 → M) ⧸ constSub 1 M) = e i :=
      fun i => QuotientAddGroup.mk_surjective (e i)
    choose r hr using hs
    let f : Fin (n + 2) → M := fun a => Fin.induction (motive := fun _ => M) 0
      (fun i x => x + (-r i 0 + r i 1)) a
    refine ⟨QuotientAddGroup.mk f, funext fun i => ?_⟩
    rw [← hr i]
    refine (mk_eq_mk_iff _ _).2 ?_
    have key : ∀ a : Fin 2, -f ((mkOfSucc i).toOrderHom a) + r i a = -f i.castSucc + r i 0 := by
      intro a
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩
      · rw [mkOfSucc_homToOrderHom_zero]
      · obtain rfl := Fin.fin_one_eq_zero a
        change -f ((mkOfSucc i).toOrderHom 1) + r i 1 = _
        rw [mkOfSucc_homToOrderHom_one]
        simp only [f, Fin.induction_succ]
        abel
    exact fun a b => (key a).trans (key b).symm

/-- `B^N A` satisfies the group Segal condition in every direction. -/
theorem gSegal_T (A : Type) [AddCommGroup A] (N : ℕ) :
    ∀ (p : Fin N) (G : Fin N → (SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ))
      (c : Fin N → SimplexCategoryᵒᵖ), G p = 𝟭 _ →
        (∀ j, j ≠ p → G j = (Functor.const _).obj (c j)) → GSegal (Functor.pi' G ⋙ T A N) := by
  induction N with
  | zero => exact fun p => p.elim0
  | succ N ih =>
    intro p G c hp hc
    have e : Functor.pi' G ⋙ T A (N + 1) =
        Functor.prod' (G 0) (Functor.pi' (fun j => G j.succ) ⋙ T A N) ⋙ bar := rfl
    rw [e]
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p, rfl⟩
    · have e' : (fun j : Fin N => G j.succ) = fun j => (Functor.const _).obj (c j.succ) :=
        funext fun j => hc _ (Fin.succ_ne_zero j)
      have e'' : Functor.pi' (fun j : Fin N => (Functor.const SimplexCategoryᵒᵖ).obj (c j.succ)) ⋙
          T A N = (Functor.const _).obj ((T A N).obj fun j => c j.succ) :=
        CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by
          simp only [Functor.const_obj_map]
          exact (T A N).map_id _
      rw [hp, e', e'']
      exact gSegal_bar_fst _
    · rw [hc 0 (Fin.succ_ne_zero p).symm]
      exact gSegal_bar_const _ _ (ih p (fun j => G j.succ) (fun j => c j.succ) hp
        fun j hj => hc _ fun h => hj (Fin.succ_injective _ h))

/-- The multi-index of a `(0)`-slice in direction `p` has `[0]` at `p`. -/
theorem len_slice {N : ℕ} (p : Fin N) (k m : Fin N → SimplexCategoryᵒᵖ) :
    ((Functor.pi' (fun j => if j < p then (Functor.const (Fin N → SimplexCategoryᵒᵖ)).obj (k j)
      else if j = p then (Functor.const _).obj (op ⦋0⦌) else
        Pi.eval (fun _ => SimplexCategoryᵒᵖ) j)).obj m p).unop.len = 0 := by
  simp

/-- A map between one-point Delta-generated spaces is an isomorphism. -/
theorem isIso_of_subsingleton {X Y : DeltaGenerated.{0}} (f : X ⟶ Y) (hX : ∀ a b : X, a = b)
    (hY : ∀ a b : Y, a = b) (x : X) : IsIso f :=
  ⟨⟨ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => x, continuous_const⟩),
    by ext a; exact hX _ _, by ext a; exact hY _ _⟩⟩

/-- The Delta-generated coreflection of a discrete space is discrete. -/
theorem discreteTopology_D (M : Type) :
    DiscreteTopology (TopCat.toDeltaGenerated.obj (TopCat.discrete.obj M)) :=
  ⟨le_bot_iff.1 TopologicalSpace.generatedBy_le⟩

/-- The direction-`p` slice of `B^N A` at `k`, as a simplicial abelian group. -/
abbrev dirSlice (A : Type) [AddCommGroup A] {N : ℕ} (p : Fin N) (k : Fin N → SimplexCategoryᵒᵖ) :
    SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{0} :=
  Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k j)) ⋙ T A N

/-- `B^N A` is a point on every `(0)`-slice in direction `p`. -/
theorem subsingleton_slice (A : Type) [AddCommGroup A] {N : ℕ} (p : Fin N)
    (k m : Fin N → SimplexCategoryᵒᵖ) :
    Subsingleton ((T A N).obj ((Functor.pi' (fun j => if j < p then
      (Functor.const (Fin N → SimplexCategoryᵒᵖ)).obj (k j) else if j = p then
        (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j)).obj m)) :=
  subsingleton_T A N _ p (len_slice p k m)

/-- `B^N A` as a levelwise discrete N-fold simplicial space. -/
abbrev D (A : Type) [AddCommGroup A] (N : ℕ) : NFoldSimplicialObject N DeltaGenerated.{0} :=
  T A N ⋙ forget AddCommGrpCat ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- In the discrete space of a group every path is constant. -/
theorem eq_of_joined_D {M : AddCommGrpCat.{0}}
    (a b : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj M)) (h : Joined a b) : a = b :=
  MonoidalSanity.eq_of_joined_discrete (Y := M) a b h

/-- A levelwise discrete simplicial abelian group satisfying `GSegal` is a Segal space. -/
theorem isSegalSpace_of_gSegal (S : SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{0}) (h : GSegal S) :
    SimplicialObject.IsSegalSpace (S ⋙ forget AddCommGrpCat ⋙ TopCat.discrete ⋙
      TopCat.toDeltaGenerated ⋙ DeltaGenerated.deltaGeneratedToTop) := by
  have h0 := h.1
  intro n
  refine MonoidalSanity.weq_of_bijective _ (fun a b hab => ?_) ⟨fun s s' e => ?_, fun e => ?_⟩
  · have hab' := hab.map (DeltaGenerated.coreflectorAdjunction.counit.app
      (TopCat.of _)).hom.continuous
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ContinuousMap.ext
      fun t => Subsingleton.elim (α := S.obj (op ⦋0⦌)) _ _))
    exact eq_of_joined_D (M := S.obj (op ⦋1⦌)) _ _ (hab'.map ((continuous_apply i).comp
      (continuous_fst.comp continuous_subtype_val)))
  · exact (h.2 n).1 (funext fun i => congrArg (fun e => e.1.1 i) e)
  · obtain ⟨s, hs⟩ := (h.2 n).2 e.1.1
    refine ⟨s, Subtype.ext (Prod.ext hs (funext fun i => ContinuousMap.ext
      fun t => Subsingleton.elim (α := S.obj (op ⦋0⦌)) _ _))⟩

/-- `B^N A` is an N-fold Segal space. -/
theorem isSegalSpace_D (A : Type) [AddCommGroup A] (N : ℕ) : IsSegalSpace (D A N) := by
  refine ⟨fun p k => ?_, fun p k k' => ?_⟩
  · exact isSegalSpace_of_gSegal (dirSlice A p k)
      (gSegal_T A N p _ k (if_pos rfl) fun j hj => if_neg hj)
  · exact MonoidalSanity.weq_of_subsingleton _ (subsingleton_slice A p k _).elim
      (subsingleton_slice A p k k').elim (0 : (T A N).obj _)

/-- `B^N A` is N-hybrid: (SC) in every direction. -/
theorem isHybrid_D (A : Type) [AddCommGroup A] (N m : ℕ) (hm : N ≤ m) : IsHybrid m (D A N) :=
  ⟨isSegalSpace_D A N, fun p hp => absurd p.isLt (by omega), fun p _ k =>
    ⟨fun a b _ => isIso_of_subsingleton _ (subsingleton_slice A p k a).elim
      (subsingleton_slice A p k b).elim (0 : (T A N).obj _),
     fun _ => discreteTopology_D _⟩⟩

/-- `B^{N+1} A` is connected at `0`. -/
theorem isConnectedSegalSpace_D (A : Type) [AddCommGroup A] (N : ℕ) :
    IsConnectedSegalSpace (D A (N + 1)) (0 : (T A (N + 1)).obj _) :=
  ⟨isSegalSpace_D A (N + 1), fun _ => MonoidalSanity.weq_of_subsingleton _
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
    (subsingleton_T A (N + 1) _ 0 rfl).elim PUnit.unit⟩

/-- The basepoint `0 ∈ (B^{N+1} A)_{0,…,0}`. -/
def bp (A : Type) [AddCommGroup A] (N : ℕ) : (D A (N + 1)).obj fun _ => op ⦋0⦌ :=
  (0 : (T A (N + 1)).obj fun _ => op ⦋0⦌)

/-- `B^{N+1} A` is a point in degree `(0, k)`. -/
theorem level_zero_eq (A : Type) [AddCommGroup A] {N : ℕ} (k : Fin N → SimplexCategoryᵒᵖ)
    (u v : (level (D A (N + 1)) 0).obj k) : u = v :=
  (subsingleton_T A (N + 1) _ 0 rfl).elim u v

/-- The loop `(1, [(0, a)], 1)` of `B^{N+1} A` at `0` with edge `a ∈ B^N A`. -/
def loopOf (A : Type) [AddCommGroup A] {N : ℕ} (k : Fin N → SimplexCategoryᵒᵖ)
    (a : (T A N).obj k) : homSpace (D A (N + 1)) (bp A N) (bp A N) k :=
  ⟨(ContinuousMap.const _ (degen _ _ k),
    (QuotientAddGroup.mk ![0, a] : (Fin 2 → (T A N).obj k) ⧸ constSub 1 _),
    ContinuousMap.const _ (degen _ _ k)), rfl, level_zero_eq A k _ _, level_zero_eq A k _ _, rfl⟩

/-- Points of `Hom(0, 0)_k` are determined by their edge. -/
theorem homSpace_ext (A : Type) [AddCommGroup A] {N : ℕ} {k : Fin N → SimplexCategoryᵒᵖ}
    (p q : homSpace (D A (N + 1)) (bp A N) (bp A N) k) (h : p.1.2.1 = q.1.2.1) :
    p = q :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => level_zero_eq A k _ _)
    (Prod.ext h (ContinuousMap.ext fun _ => level_zero_eq A k _ _)))

/-- The comparison `B^N A → Ω_0 B^{N+1} A`, `a ↦ (1, [(0, a)], 1)`. -/
def toLooping (A : Type) [AddCommGroup A] (N : ℕ) :
    D A N ⟶ looping (D A (N + 1)) (bp A N) where
  app k := TopCat.toDeltaGenerated.map
    (@TopCat.ofHom ((T A N).obj k) _ ⊥ _ (@ContinuousMap.mk _ _ ⊥ _ (loopOf A k) continuous_bot))
  naturality k k' φ := by
    ext a
    refine homSpace_ext A _ _ (congrArg QuotientAddGroup.mk (funext fun x => ?_))
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x, rfl⟩
    · exact (((T A N).map φ).hom.map_zero).symm
    · obtain rfl := Fin.fin_one_eq_zero x
      rfl

/-- `B^N A → Ω_0 B^{N+1} A` is a levelwise weak homotopy equivalence. -/
theorem toLooping_weq (A : Type) [AddCommGroup A] (N : ℕ) :
    levelwiseWeakEquivalences N (toLooping A N) := fun k => by
  refine MonoidalSanity.weq_of_bijective _ (fun p q hpq => ?_) ⟨fun a b e => ?_, fun p => ?_⟩
  · have h' := hpq.map (DeltaGenerated.coreflectorAdjunction.counit.app
      (TopCat.of (homSpace (D A (N + 1)) (bp A N) (bp A N) k))).hom.continuous
    exact homSpace_ext A _ _ (eq_of_joined_D (M := (T A (N + 1)).obj _) _ _
      (h'.map (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))
  · have e' : loopOf A k a = loopOf A k b := e
    have h0 : (QuotientAddGroup.mk (![0, a] : Fin 2 → (T A N).obj k) :
        (Fin 2 → (T A N).obj k) ⧸ constSub 1 _) =
          QuotientAddGroup.mk (![0, b] : Fin 2 → (T A N).obj k) := congrArg (fun p => p.1.2.1) e'
    have h := (mk_eq_mk_iff _ _).1 h0 0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, zero_add] at h
    exact (neg_add_eq_zero (G := (T A N).obj k)).1 h.symm
  · obtain ⟨g, hg⟩ : ∃ g : Fin 2 → (T A N).obj k,
        (QuotientAddGroup.mk g : (Fin 2 → (T A N).obj k) ⧸ constSub 1 _) =
          (p : homSpace (D A (N + 1)) (bp A N) (bp A N) k).1.2.1 :=
      QuotientAddGroup.mk_surjective _
    refine ⟨-g 0 + g 1, homSpace_ext A _ _ ?_⟩
    show (QuotientAddGroup.mk (![0, -g 0 + g 1] : Fin 2 → (T A N).obj k) :
      (Fin 2 → (T A N).obj k) ⧸ constSub 1 _) = _
    rw [← hg]
    refine (mk_eq_mk_iff _ _).2 fun a b => ?_
    have key : ∀ x : Fin 2, -((![0, -g 0 + g 1] : Fin 2 → (T A N).obj k) x) + g x = g 0 :=
      fun x => by
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨x, rfl⟩
        · rw [Matrix.cons_val_zero, neg_zero, zero_add]
        · obtain rfl := Fin.fin_one_eq_zero x
          rw [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          abel
    exact (key a).trans (key b).symm

/-- The Eilenberg–MacLane tower: the discrete abelian group `A` (a 0-fold Segal space) with
its symmetric monoidal structure, deloopings `X^(i+1) = B^{i+1} A` pointed at `0`. -/
def emTower (A : Type) [AddCommGroup A] : SymmetricMonoidalStructure (D A 0) where
  delooping i := D A (0 + i + 1)
  basepoint i := bp A (0 + i)
  isMonoidal i := ⟨isHybrid_D A _ (i + 1) (by omega), isConnectedSegalSpace_D A (0 + i)⟩
  loopingIso := Localization.isoOfHom _ _ (toLooping A 0) (toLooping_weq A 0)
  loopingIsoSucc i := Localization.isoOfHom _ _ (toLooping A (0 + i + 1))
    (toLooping_weq A (0 + i + 1))

end EMTowerPrep

/-- The inhabitant: the symmetric monoidal structure on the discrete space `ℤ/2`, the E∞-space
`ℤ/2` with its Eilenberg–MacLane deloopings `X^(i+1) = B^{i+1}(ℤ/2)` (iterated bar
constructions, levelwise discrete, pointed at `0`). Non-degenerate: the carrier has two points
and the first delooping two distinct 1-morphisms.
Catalogue: qt-def-symmetric-monoidal-category-4. -/
def symmetricMonoidalStructure_bZ2_prepWitness :
    SymmetricMonoidalStructure (EMTowerPrep.D (ZMod 2) 0) :=
  EMTowerPrep.emTower (ZMod 2)

/-- Non-degeneracy: the carrier `X_{()}` of `symmetricMonoidalStructure_bZ2_prepWitness` is
`ℤ/2`, two points. -/
def underlyingEquivZMod2_prepWitness :
    (EMTowerPrep.D (ZMod 2) 0).obj (fun _ => op ⦋0⦌) ≃ ZMod 2 :=
  Equiv.refl _

/-- Non-degeneracy: the carrier of `symmetricMonoidalStructure_bZ2_prepWitness` is not a
subsingleton, unlike that of `pointSymmetricMonoidal`. -/
theorem not_subsingleton_bZ2_prepWitness :
    ¬ Subsingleton ((EMTowerPrep.D (ZMod 2) 0).obj (fun _ => op ⦋0⦌)) := fun h =>
  absurd (underlyingEquivZMod2_prepWitness.symm.injective
    (h.elim (underlyingEquivZMod2_prepWitness.symm 0) (underlyingEquivZMod2_prepWitness.symm 1)))
    (by simp)

/-- Non-degeneracy: the first delooping `B(ℤ/2)` of `symmetricMonoidalStructure_bZ2_prepWitness`
has two distinct 1-morphisms `[(0, 0)] ≠ [(0, 1)]`. -/
theorem loop_ne_bZ2_prepWitness :
    (QuotientAddGroup.mk ![0, 0] : (Fin 2 → ZMod 2) ⧸ EMTowerPrep.constSub 1 (ZMod 2)) ≠
      QuotientAddGroup.mk ![0, 1] := fun h => by
  have := (EMTowerPrep.mk_eq_mk_iff _ _).1 h 0 1
  simp at this

end CategoryTheory.NFoldSimplicialObject

