/-
The tracks of forgetting the module colours on split families times an operad, and their splitting.
-/
import Canon.Lemmas.InfinityCat.FreeSections.PointStage
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitFamilies
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TrackHorn
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TransportInvertible

/-!
# Tracks on split families

On pairs of a split family and an object of an operad the forgetting of the module colours is a
homotopy of the identity that keeps the algebra part and ends in it.  Over such a pair the track
and the projections to the module points form an inert partition, so transport along them splits
a symmetric monoidal ∞-category (Lurie, *Higher algebra*, 4.2.2.9).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.splitProj`, `FieldTheoryResults.DefectTriple.dropTracks`,
  `FieldTheoryResults.DefectTriple.algebraPart`.
* `FieldTheoryResults.DefectTriple.moduleValues`, `FieldTheoryResults.DefectTriple.modulePoints`: the second
  component, with `FieldTheoryResults.DefectTriple.exists_isEquivalence_lift_modulePoints`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat ChainFactorization InfinityCat.LeftModulesCartesian

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily

variable {E : SSet.{u}} (p : E ⟶ NFin.{u})

/-- The projection of pairs of a split family and an object of the operad. -/
def splitProj : nerve SplitFamily.{u} ⊗ E ⟶ NFin.{u} :=
  (nerveMap splitInclusion ▷ E) ≫ smashProj moduleEnvelope p

variable (E) in
/-- The forgetting of the module colours, as a homotopy on the pairs. -/
def dropTracks : Δ[1] ⊗ (nerve SplitFamily.{u} ⊗ E) ⟶ nerve SplitFamily.{u} ⊗ E :=
  lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ HigherCat.nerveHomotopyMap dropUnit) (snd _ _ ≫ snd _ _)

variable (E) in
/-- The tracks start at the identity. -/
theorem endIncl_zero_dropTracks : endIncl 0 _ ≫ dropTracks E = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [dropTracks])
  rw [Category.assoc, dropTracks, lift_fst, Category.id_comp, ← Category.assoc]
  have e : endIncl 0 (nerve SplitFamily.{u} ⊗ E) ≫ lift (snd _ _ ≫ fst _ _) (fst _ _) =
      fst _ _ ≫ SSet.ι₀ := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
  rw [e, Category.assoc, HigherCat.nerveHomotopyMap_ι₀]
  exact Category.comp_id _

variable (E) in
/-- The tracks end at the forgetting of the module colours. -/
theorem endIncl_one_dropTracks :
    endIncl 1 _ ≫ dropTracks E = nerveMap dropModules ▷ E := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [dropTracks])
  rw [Category.assoc, dropTracks, lift_fst, whiskerRight_fst, ← Category.assoc]
  have e : endIncl 1 (nerve SplitFamily.{u} ⊗ E) ≫ lift (snd _ _ ≫ fst _ _) (fst _ _) =
      fst _ _ ≫ SSet.ι₁ := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
  rw [e, Category.assoc, HigherCat.nerveHomotopyMap_ι₁]

variable (E) in
/-- The pairs with a family of algebra colours. -/
def algebraPart : (nerve SplitFamily.{u} ⊗ E).Subcomplex :=
  (InfinityCat.fullSubcomplex (nerve SplitFamily.{u})
    {x | IsAlgebraFamily (nerveEquiv x)}).preimage (fst _ _)

variable (E) in
/-- A simplex is in the algebra part when all its objects are families of algebra colours. -/
theorem mem_algebraPart {d : SimplexCategoryᵒᵖ} {k : (nerve SplitFamily.{u} ⊗ E).obj d}
    (h : ∀ i, IsAlgebraFamily ((k.1 : ComposableArrows SplitFamily.{u} d.unop.len).obj i)) :
    k ∈ (algebraPart E).obj d :=
  fun φ => h ((SimplexCategory.Hom.toOrderHom φ) 0)

variable (E) in
/-- The tracks keep the algebra part. -/
theorem range_dropTracks_le :
    Subcomplex.range ((Δ[1] : SSet.{u}) ◁ (algebraPart E).ι ≫ dropTracks E) ≤ algebraPart E := by
  rintro d _ ⟨⟨t, k, hk⟩, rfl⟩
  refine mem_algebraPart E fun i => ?_
  have hki : IsAlgebraFamily ((k.1 : ComposableArrows SplitFamily.{u} d.unop.len).obj i) :=
    hk (SimplexCategory.const ⦋0⦌ d.unop i)
  change IsAlgebraFamily ((HigherCat.natTransCylinder dropUnit.{u}).obj
    (SSet.stdSimplex.asOrderHom t i, (k.1 : ComposableArrows SplitFamily.{u} d.unop.len).obj i))
  generalize SSet.stdSimplex.asOrderHom t i = s
  fin_cases s
  · exact hki
  · exact isAlgebraFamily_dropModules _

variable (E) in
/-- The tracks end in the algebra part. -/
theorem range_endIncl_one_dropTracks_le :
    Subcomplex.range (endIncl 1 _ ≫ dropTracks E) ≤ algebraPart E := by
  rw [endIncl_one_dropTracks]
  rintro d _ ⟨k, rfl⟩
  exact mem_algebraPart E fun i => isAlgebraFamily_dropModules _

/-- The split family of a vertex. -/
abbrev familyAt (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) : SplitFamily.{u} :=
  nerveEquiv k.1

/-- The pointed set under the object of the operad of a vertex. -/
abbrev baseAt (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) : FinPtd.{u} :=
  nerveEquiv (p.app _ k.2)

/-- The value of the projection at a vertex. -/
theorem splitProj_app (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) :
    (splitProj p).app _ k = NFin.pt ((familyAt k).obj.card * (baseAt p k).card) :=
  ComposableArrows.ext₀ rfl

/-- The value of the projection at a morphism of families over an object of the operad. -/
theorem splitProj_app_edge {X Y : SplitFamily.{u}} (f : X ⟶ Y) (e : E _⦋0⦌) :
    (splitProj p).app (op ⦋1⦌) (ComposableArrows.mk₁ f, E.σ 0 e) =
      ComposableArrows.mk₁ (FinPtd.smash.{u}.map
        ((f.hom.1.2, 𝟙 (nerveEquiv (p.app _ e))) :
          (FinPtd.of.{u} X.obj.card, nerveEquiv (p.app _ e)) ⟶
            (FinPtd.of.{u} Y.obj.card, nerveEquiv (p.app _ e)))) := by
  change (CategoryTheory.Functor.prod'
      ((ComposableArrows.mk₁ f : ComposableArrows SplitFamily.{u} 1) ⋙ splitInclusion ⋙
        ModuleFamily.indexFunctor)
      (p.app _ (E.σ 0 e) : ComposableArrows FinPtd.{u} 1) ⋙ FinPtd.smash) = _
  rw [σ_naturality_apply]
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine congrArg FinPtd.smash.map (Prod.ext rfl ?_)
  exact (p.app _ e : ComposableArrows FinPtd.{u} 0).map_id 0

/-- The track at a vertex. -/
theorem cylinderEdge_dropTracks (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) :
    cylinderEdge (dropTracks E) k =
      (ComposableArrows.mk₁ (toDropModules (familyAt k)), E.σ 0 k.2) := by
  refine Prod.ext ?_ ?_
  · change (fst (nerve SplitFamily.{u}) E).app _ (cylinderEdge (dropTracks E) k) = _
    rw [← cylinderEdge_comp, dropTracks, lift_fst, cylinderEdge, ← Category.assoc]
    refine Eq.trans ?_ (InfinityCat.FreeSections.yonedaEquiv_lift_nerveHomotopyMap
      dropUnit.{u} (familyAt k))
    refine congrArg (fun f => SSet.yonedaEquiv (f ≫ HigherCat.nerveHomotopyMap dropUnit)) ?_
    exact CartesianMonoidalCategory.hom_ext _ _
      (by
        simp [familyAt, const_comp]
        exact congrArg SSet.const (nerveEquiv.symm_apply_apply k.1).symm) (by simp)
  · change (snd (nerve SplitFamily.{u}) E).app _ (cylinderEdge (dropTracks E) k) = _
    rw [← cylinderEdge_comp, dropTracks, lift_snd, cylinderEdge, lift_snd_assoc, const_comp]
    exact SSet.yonedaEquiv_const_one _

/-- The vertex over the module colour. -/
def moduleVertex (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌ :=
  (nerveEquiv.symm moduleColour, k.2)

/-- The module points of a vertex. -/
abbrev ModulePoint (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) : Type u :=
  ULift.{u} {i : Fin (familyAt k).obj.points.1 // i ∈ (familyAt k).obj.points.2}

/-- The projection to a module point, as an edge. -/
def pointEdge (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) (c : ModulePoint k) :
    Edge k (moduleVertex k) :=
  Edge.mk (ComposableArrows.mk₁ (toModule (familyAt k) c.down.2), E.σ 0 k.2)
    (Prod.ext (ComposableArrows.ext₀ rfl) (δ_comp_σ_succ_apply (0 : Fin 1) k.2))
    (Prod.ext (ComposableArrows.ext₀ rfl) (δ_comp_σ_self_apply (0 : Fin 1) k.2))

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- The second component at a vertex: a value over the module colour for each module point. -/
abbrev moduleValues (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) : SSet.{u} :=
  ∏ᶜ fun _ : ModulePoint k => (fibre q ((splitProj p).app _ (moduleVertex k)) : SSet.{u})

variable {p q}

/-- The pointed maps to the algebra points and to the module points of a split family, tensored
with a pointed set, are inert and every point survives exactly one of them. -/
theorem isInert_partition (X : SplitFamily.{u}) (P : FinPtd.{u}) :
    (FinPtd.IsInert (FinPtd.smash.{u}.map (((toDropModules X).hom.1.2, 𝟙 P) :
        (FinPtd.of.{u} X.obj.card, P) ⟶ (FinPtd.of.{u} (dropModulesObj X).obj.card, P)))) ∧
    (∀ (i : Fin X.obj.points.1) (hi : i ∈ X.obj.points.2),
      FinPtd.IsInert (FinPtd.smash.{u}.map (((toModule X hi).hom.1.2, 𝟙 P) :
        (FinPtd.of.{u} X.obj.card, P) ⟶ (FinPtd.of.{u} moduleColour.obj.card, P)))) ∧
    ∀ z : Fin (X.obj.card * P.card), ∃! c : Option {i // i ∈ X.obj.points.2},
      (Option.elim c
        (FinPtd.smash.{u}.map (((toDropModules X).hom.1.2, 𝟙 P) :
          (FinPtd.of.{u} X.obj.card, P) ⟶
            (FinPtd.of.{u} (dropModulesObj X).obj.card, P)) z).isSome
        fun i => (FinPtd.smash.{u}.map (((toModule X i.2).hom.1.2, 𝟙 P) :
          (FinPtd.of.{u} X.obj.card, P) ⟶ (FinPtd.of.{u} moduleColour.obj.card, P)) z).isSome)
        = true := by
  have key : ∀ {n : ℕ} (f : Fin X.obj.card → Option (Fin n)), (∀ y, ∃! x, f x = some y) →
      FinPtd.IsInert (FinPtd.smash.{u}.map ((f, 𝟙 P) :
        (FinPtd.of.{u} X.obj.card, P) ⟶ (FinPtd.of.{u} n, P))) := by
    intro n f hf w
    change ∃! z : Fin (X.obj.card * P.card), (f (finProdFinEquiv.symm z).1).bind
      (fun x => (some (finProdFinEquiv.symm z).2).map fun y => finProdFinEquiv (x, y)) =
        some (w : Fin (n * P.card))
    obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective w
    obtain ⟨a, ha, hau⟩ := hf x
    refine ⟨finProdFinEquiv (a, y), ?_, fun z hz => ?_⟩
    · simp only [Equiv.symm_apply_apply, ha]
      rfl
    · obtain ⟨⟨a', y'⟩, rfl⟩ := finProdFinEquiv.surjective z
      simp only [Equiv.symm_apply_apply] at hz
      obtain ⟨x', hx', hxy⟩ := Option.bind_eq_some_iff.1 hz
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective (Option.some.inj hxy))
      rw [hau a' hx']
  refine ⟨key _ fun t => ?_, fun i hi => key _ fun t => ?_, fun z => ?_⟩
  · refine ⟨member X ((Fintype.equivFin (AlgebraPoint X)).symm t).1, ?_, fun a ha => ?_⟩
    · change dropMap X ((member X).symm (member X _)) = some t
      rw [Equiv.symm_apply_apply]
      exact (dropMap_eq_some X _ t).2 rfl
    · rw [(dropMap_eq_some X _ t).1 ha, Equiv.apply_symm_apply]
  · refine ⟨member X i, (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)),
      fun a ha => ?_⟩
    by_contra h
    exact Option.some_ne_none t (ha.symm.trans (if_neg h))
  · obtain ⟨⟨a, y⟩, rfl⟩ := finProdFinEquiv.surjective z
    obtain ⟨i, rfl⟩ := (member X).surjective a
    have hsome : ∀ {n : ℕ} (f : Fin X.obj.card → Option (Fin n)),
        (FinPtd.smash.{u}.map ((f, 𝟙 P) : (FinPtd.of.{u} X.obj.card, P) ⟶ (FinPtd.of.{u} n, P))
          (finProdFinEquiv (member X i, y))).isSome = (f (member X i)).isSome := fun {n} f => by
      change ((f (finProdFinEquiv.symm (finProdFinEquiv (member X i, y))).1).bind fun x =>
        (some (finProdFinEquiv.symm (finProdFinEquiv (member X i, y))).2).map fun y' =>
          finProdFinEquiv (x, y')).isSome = _
      rw [Equiv.symm_apply_apply]
      cases f (member X i) <;> rfl
    have hdrop : ((toDropModules X).hom.1.2 (member X i)).isSome = true ↔
        i ∉ X.obj.points.2 := by
      change (dropMap X ((member X).symm (member X i))).isSome = true ↔ _
      rw [Equiv.symm_apply_apply, dropMap]
      split <;> simp_all
    have hmod : ∀ j : {j // j ∈ X.obj.points.2},
        ((toModule X j.2).hom.1.2 (member X i)).isSome = true ↔ i = j.1 := fun j => by
      change (if member X i = member X j.1 then some (0 : Fin 1) else none).isSome = true ↔ _
      simp only [(member X).apply_eq_iff_eq]
      split <;> simp_all
    by_cases hi : i ∈ X.obj.points.2
    · refine ⟨some ⟨i, hi⟩, (hsome _).trans ((hmod ⟨i, hi⟩).2 rfl), ?_⟩
      rintro (_ | j) hc
      · exact absurd hi (hdrop.1 ((hsome _).symm.trans hc))
      · exact congrArg some (Subtype.ext ((hmod j).1 ((hsome _).symm.trans hc)).symm)
    · refine ⟨none, (hsome _).trans (hdrop.2 hi), ?_⟩
      rintro (_ | j) hc
      · rfl
      · exact absurd (((hmod j).1 ((hsome _).symm.trans hc)).symm ▸ j.2) hi

/-- The functors associated to edges over the maps of an inert partition are jointly an
equivalence. -/
theorem isEquivalence_pi_lift_of_partition_edges [IsSymmetricMonoidal q] {K : Type u} {m : ℕ}
    {k : K → ℕ} (α : ∀ c, FinPtd.of.{u} m ⟶ FinPtd.of (k c)) (hα : ∀ c, FinPtd.IsInert (α c))
    (hpart : ∀ j : Fin m, ∃! c, α c j ≠ none) {s : NFin.{u} _⦋0⦌} (hs : s = NFin.pt m)
    {t : K → NFin.{u} _⦋0⦌} (ht : ∀ c, t c = NFin.pt (k c)) (φ : ∀ c, Edge s (t c))
    (hφ : ∀ c, (φ c).edge = ComposableArrows.mk₁ (α c))
    {G : ∀ c, (fibre q s : SSet.{u}) ⟶ fibre q (t c)}
    (hG : ∀ c, IsAssociatedFunctor q (φ c) (G c)) : IsEquivalence (Pi.lift G) := by
  obtain rfl : t = fun c => NFin.pt (k c) := funext ht
  subst hs
  refine isEquivalence_pi_lift_of_partition hα hpart fun c => ?_
  rw [show nerve.edgeMk (α c) = φ c from Edge.ext (hφ c).symm]
  exact hG c

/-- A family of functors that is jointly an equivalence, with one member set apart, is an
equivalence to the product of that member's target and the product of the others. -/
theorem isEquivalence_lift_pi_of_option {A : SSet.{u}} {ι : Type u}
    {Z : Option ι → SSet.{u}} (G : ∀ c, A ⟶ Z c) (hG : IsEquivalence (Pi.lift G)) :
    IsEquivalence (lift (G none) (Pi.lift fun i => G (some i))) := by
  have := hG.1
  have := hG.2.1
  let e : (∏ᶜ Z) ⟶ Z none ⊗ ∏ᶜ fun i => Z (some i) :=
    lift (Pi.π Z none) (Pi.lift fun i => Pi.π Z (some i))
  let e' : (Z none ⊗ ∏ᶜ fun i => Z (some i)) ⟶ ∏ᶜ Z :=
    Pi.lift fun c => match c with
      | none => fst _ _
      | some i => snd _ _ ≫ Pi.π (fun i => Z (some i)) i
  have h₁ : e ≫ e' = 𝟙 _ := Pi.hom_ext _ _ fun c => by
    rw [Category.assoc, Pi.lift_π, Category.id_comp]
    cases c with
    | none => exact lift_fst _ _
    | some i => rw [lift_snd_assoc, Pi.lift_π]
  have h₂ : e' ≫ e = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.id_comp, Pi.lift_π]
    · refine Pi.hom_ext _ _ fun i => ?_
      rw [Category.id_comp, Category.assoc, Category.assoc, lift_snd_assoc, Pi.lift_π,
        Pi.lift_π]
  have : IsIso e := ⟨e', h₁, h₂⟩
  have : Quasicategory (Z none ⊗ ∏ᶜ fun i => Z (some i) : SSet.{u}) :=
    quasicategory_of_iso (asIso e)
  have h := hG.comp (isEquivalence_of_isIso (F := e))
  have : Pi.lift G ≫ e = lift (G none) (Pi.lift fun i => G (some i)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [e]) (Pi.hom_ext _ _ fun i => by simp [e])
  rwa [this] at h

/-- **The tracks split.**  Transport along the track at a vertex and along the projections to its
module points is an equivalence, for any choice of these transports. -/
theorem isEquivalence_lift_modulePoints [IsSymmetricMonoidal q]
    (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌)
    {φ : (fibre q ((splitProj p).app _ k) : SSet.{u}) ⟶
      fibre q ((endIncl 1 _ ≫ dropTracks E ≫ splitProj p).app _ k)}
    (hφ : IsAssociatedFunctor q
      (trackEdge (splitProj p) (dropTracks E) (endIncl_zero_dropTracks E) k) φ)
    {ψ : ∀ c : ModulePoint k, (fibre q ((splitProj p).app _ k) : SSet.{u}) ⟶
      fibre q ((splitProj p).app _ (moduleVertex k))}
    (hψ : ∀ c, IsAssociatedFunctor q ((pointEdge k c).map (splitProj p)) (ψ c)) :
    IsEquivalence (lift φ (Pi.lift ψ)) := by
  obtain ⟨hdrop, hmod, hpart⟩ := isInert_partition (familyAt k) (baseAt p k)
  let t : Option (ModulePoint k) → NFin.{u} _⦋0⦌ :=
    fun c => Option.elim c ((endIncl 1 _ ≫ dropTracks E ≫ splitProj p).app _ k)
      fun _ => (splitProj p).app _ (moduleVertex k)
  let G : ∀ c, (fibre q ((splitProj p).app _ k) : SSet.{u}) ⟶ fibre q (t c) := fun c => match c with
    | none => φ
    | some c => ψ c
  refine isEquivalence_lift_pi_of_option (Z := fun c => (fibre q (t c) : SSet.{u})) G ?_
  let n : Option (ModulePoint k) → ℕ := fun c => Option.elim c
    ((dropModulesObj (familyAt k)).obj.card * (baseAt p k).card)
    fun _ => moduleColour.{u}.obj.card * (baseAt p k).card
  let α : ∀ c, FinPtd.of.{u} ((familyAt k).obj.card * (baseAt p k).card) ⟶ FinPtd.of (n c) := fun c => match c with
    | none => FinPtd.smash.{u}.map (((toDropModules (familyAt k)).hom.1.2, 𝟙 (baseAt p k)) :
        (FinPtd.of.{u} (familyAt k).obj.card, baseAt p k) ⟶
          (FinPtd.of.{u} (dropModulesObj (familyAt k)).obj.card, baseAt p k))
    | some c => FinPtd.smash.{u}.map (((toModule (familyAt k) c.down.2).hom.1.2, 𝟙 (baseAt p k)) :
        (FinPtd.of.{u} (familyAt k).obj.card, baseAt p k) ⟶
          (FinPtd.of.{u} moduleColour.obj.card, baseAt p k))
  let φs : ∀ c, Edge ((splitProj p).app _ k) (t c) := fun c => match c with
    | none => trackEdge (splitProj p) (dropTracks E) (endIncl_zero_dropTracks E) k
    | some c => (pointEdge k c).map (splitProj p)
  refine isEquivalence_pi_lift_of_partition_edges (k := n) α ?_ ?_ (splitProj_app p k) ?_ φs ?_ ?_
  · rintro (_ | c)
    · exact hdrop
    · exact hmod _ c.down.2
  · intro z
    obtain ⟨c, hc, hcu⟩ := hpart z
    refine ⟨c.map ULift.up, ?_, ?_⟩
    · rcases c with _ | c
      · exact fun h => Bool.false_ne_true ((congrArg Option.isSome h).symm.trans hc)
      · exact fun h => Bool.false_ne_true ((congrArg Option.isSome h).symm.trans hc)
    · intro c' hc'
      obtain ⟨c'', rfl⟩ : ∃ c'', Option.map ULift.up c'' = c' :=
        ⟨c'.map ULift.down, by cases c' <;> rfl⟩
      refine congrArg (Option.map ULift.up) (hcu c'' ?_)
      rcases c'' with _ | c''
      · exact Option.isSome_iff_ne_none.2 hc'
      · exact Option.isSome_iff_ne_none.2 hc'
  · rintro (_ | c)
    · refine ComposableArrows.ext₀ ?_
      change (((endIncl 1 _ ≫ dropTracks E ≫ splitProj p).app _ k :
        ComposableArrows FinPtd.{u} 0)).obj 0 = _
      rw [← Category.assoc, endIncl_one_dropTracks]
      rfl
    · exact splitProj_app p (moduleVertex k)
  · rintro (_ | c)
    · change cylinderEdge (dropTracks E ≫ splitProj p) k = _
      exact (cylinderEdge_comp (dropTracks E) (splitProj p) k).trans
        ((congrArg ((splitProj p).app _) (cylinderEdge_dropTracks k)).trans
          (splitProj_app_edge p _ k.2))
    · exact splitProj_app_edge p (toModule (familyAt k) c.down.2) k.2
  · rintro (_ | c)
    · exact hφ
    · exact hψ c

/-- The splitting at every vertex. -/
theorem exists_isEquivalence_lift_modulePoints [hq : IsSymmetricMonoidal q]
    (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) :
    ∃ φ, IsAssociatedFunctor q
        (trackEdge (splitProj p) (dropTracks E) (endIncl_zero_dropTracks E) k) φ ∧
      ∃ ψ : ∀ _ : ModulePoint k, (fibre q ((splitProj p).app _ k) : SSet.{u}) ⟶
          fibre q ((splitProj p).app _ (moduleVertex k)),
        (∀ c, IsAssociatedFunctor q ((pointEdge k c).map (splitProj p)) (ψ c)) ∧
          IsEquivalence (lift φ (Pi.lift ψ)) := by
  obtain ⟨φ, hφ⟩ := hq.isCoCartesianFibration.exists_isAssociatedFunctor
    (trackEdge (splitProj p) (dropTracks E) (endIncl_zero_dropTracks E) k)
  choose ψ hψ using fun c => hq.isCoCartesianFibration.exists_isAssociatedFunctor
    ((pointEdge k c).map (splitProj p))
  exact ⟨φ, hφ, ψ, hψ, isEquivalence_lift_modulePoints k hφ hψ⟩

variable (q) in
/-- A chosen second component: transport to the module points. -/
def modulePoints [hq : IsSymmetricMonoidal q] (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) :
    (fibre q ((splitProj p).app _ k) : SSet.{u}) ⟶ moduleValues p q k :=
  Pi.lift (exists_isEquivalence_lift_modulePoints (p := p) (q := q) k).choose_spec.2.choose

/-- The chosen second component splits the fibre with transport along the track. -/
theorem exists_isEquivalence_modulePoints [IsSymmetricMonoidal q]
    (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) :
    ∃ φ, IsAssociatedFunctor q
        (trackEdge (splitProj p) (dropTracks E) (endIncl_zero_dropTracks E) k) φ ∧
      IsEquivalence (lift φ (modulePoints (p := p) q k)) :=
  ⟨_, (exists_isEquivalence_lift_modulePoints (p := p) (q := q) k).choose_spec.1,
    (exists_isEquivalence_lift_modulePoints (p := p) (q := q) k).choose_spec.2.choose_spec.2⟩

/-- The chosen components are transports along the projections to the module points. -/
theorem isAssociatedFunctor_modulePoints [IsSymmetricMonoidal q]
    (k : (nerve SplitFamily.{u} ⊗ E) _⦋0⦌) (c : ModulePoint k) :
    IsAssociatedFunctor q ((pointEdge k c).map (splitProj p))
      (modulePoints (p := p) q k ≫ Pi.π _ c) := by
  rw [modulePoints, Pi.lift_π]
  exact (exists_isEquivalence_lift_modulePoints (p := p) (q := q) k).choose_spec.2.choose_spec.1 c

end FieldTheoryResults.DefectTriple

end
