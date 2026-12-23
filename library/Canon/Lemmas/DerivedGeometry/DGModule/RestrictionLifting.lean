import Canon.Lemmas.DerivedGeometry.DG.PrescribedBoundary
import Canon.Lemmas.DerivedGeometry.DGModule.RestrictionEdge
import Canon.Lemmas.InfinityCat.CoherentRelativeLifting

/-!
# Lifting through a semifree model of a restriction of scalars

Let the map of tuples `X → Y` over `φ` be given at every position by an acyclic surjection.  Over
a simplex of maps of algebras, a simplex of maps into `Y` lifts to one into `X` with any given
boundary: the values on tuples of generators are chosen by induction on the rank, first with the
given faces and image, and then corrected by a primitive in the kernel that vanishes on the
boundary.

## Main results

* `DerivedGeometry.isLiftingCoCartesianRel_restrictionHom`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject DerivedGeometry.Koszul MonoidalCategory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {Y : SemifreeTuple k} (φ : R.1 ⟶ Y.alg.1) (M : Fin Y.index.card → SemifreeModule R.1.obj)
  (q : ∀ a, (M a).toDGModule ⟶ (Y.obj a).toDGModule.restrictScalars φ.hom)

/-- An acyclic surjection is surjective. -/
theorem restrictionMap_surjective {a : Fin Y.index.card} (hq : DGModule.IsAcyclicSurjection (q a)) :
    Function.Surjective (restrictionMap φ M q a) := fun w => by
  induction w using DGModule.induction_on with
  | h₀ => exact ⟨0, map_zero _⟩
  | hadd y z hy hz =>
    obtain ⟨v, rfl⟩ := hy
    obtain ⟨v', rfl⟩ := hz
    exact ⟨v + v', map_add _ _ _⟩
  | hmem m y hy =>
    obtain ⟨v, -, hv⟩ := hq.1 m y hy
    exact ⟨v, hv⟩

/-- A morphism followed by the extension of `q`. -/
theorem comp_restrictionLevelHom_maps {Z : ModuleTuple.{u} k} {d : SimplexCategoryᵒᵖ}
    (G : Z ⟶ (restrictionTuple M).level d) (j : Fin Y.index.card) (z : ∀ a, (Z.obj a).Homog) :
    ((G ≫ restrictionLevelHom φ M q d).maps j).toFun z =
      restrictionLevel φ M q d j ((G.maps j).toFun z) := by
  change ((crossing _ _ _).negOnePow : ℤ) •
    restrictionLevel φ M q d j ((G.maps j).toFun z) = _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
  have key : ∀ c, c ∈ fibre (G.indexHom ≫ 𝟙 Y.index : Z.index ⟶ Y.index) j →
      G.indexHom c = some j := fun c hc => by
    have hc' : (G.indexHom c).bind some = some j := mem_fibre.1 hc
    revert hc'
    cases G.indexHom c <;> exact _root_.id
  obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
  exact lt_irrefl _ h

/-- The restriction to a face of the map given by a simplex. -/
theorem yonedaEquiv_boundary_face {A : SSet.{u}} {n : ℕ} (c : Fin (n + 2)) (s : A _⦋n + 1⦌) :
    SSet.yonedaEquiv (SSet.boundary.ι c ≫ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫
      SSet.yonedaEquiv.symm s) = A.δ c s := by
  rw [SSet.boundary.ι_ι_assoc, SSet.stdSimplex.yonedaEquiv_δ_comp]
  exact congrArg _ (SSet.yonedaEquiv.apply_symm_apply s)

/-- Two faces of a map out of a boundary agree where they meet. -/
theorem map_boundary_face {A : SSet.{u}} {n : ℕ} (y : (∂Δ[n + 1] : SSet.{u}) ⟶ A)
    (a b : Fin (n + 2)) {d' : SimplexCategoryᵒᵖ} (θ θ' : op ⦋n⦌ ⟶ d')
    (h : (SimplexCategory.δ a).op ≫ θ = (SimplexCategory.δ b).op ≫ θ') :
    A.map θ (SSet.yonedaEquiv (SSet.boundary.ι a ≫ y)) =
      A.map θ' (SSet.yonedaEquiv (SSet.boundary.ι b ≫ y)) := by
  have hval : ∀ (c : Fin (n + 2)) (η : op ⦋n⦌ ⟶ d'),
      y.app d' ((∂Δ[n + 1] : SSet.{u}).map η (SSet.yonedaEquiv (SSet.boundary.ι c))) =
        A.map η (SSet.yonedaEquiv (SSet.boundary.ι c ≫ y)) := fun c η =>
    (NatTrans.naturality_apply y η _).trans
      (congrArg _ (SSet.yonedaEquiv_comp (SSet.boundary.ι c) y).symm)
  refine (hval a θ).symm.trans (Eq.trans ?_ (hval b θ'))
  exact congrArg (fun z => y.app d' z) (Subtype.ext
    (congrArg (fun η : op ⦋n + 1⦌ ⟶ d' => SSet.stdSimplex.objEquiv.symm η.unop) h))

/-- Elements that agree wherever two faces meet form a sphere. -/
theorem isSphere_of_map_eq {A : SimplicialObject AddCommGrpCat.{u}} {n : ℕ}
    {x : Fin (n + 2) → A _⦋n⦌}
    (h : ∀ (a b : Fin (n + 2)) (d' : SimplexCategoryᵒᵖ) (θ θ' : op ⦋n⦌ ⟶ d'),
      (SimplexCategory.δ a).op ≫ θ = (SimplexCategory.δ b).op ≫ θ' →
        A.map θ (x a) = A.map θ' (x b)) : IsSphere x := by
  cases n with
  | zero => trivial
  | succ m =>
    exact fun a b hab => h b.succ a.castSucc _ _ _
      (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_δ hab))

/-- An element of positive degree has no faces if all its faces are zero. -/
theorem hasNoFaces_succ_iff {A : SimplicialObject AddCommGrpCat.{u}} {n : ℕ} {x : A _⦋n + 1⦌} :
    HasNoFaces x ↔ ∀ c, A.δ c x = 0 :=
  Iff.rfl

/-- A simplex of a subcomplex has a given boundary if it has the given faces. -/
theorem boundary_comp_eq {A : SSet.{u}} {P : A.Subcomplex} {n : ℕ}
    (y : (∂Δ[n + 1] : SSet.{u}) ⟶ (P : SSet.{u})) (H : A _⦋n + 1⦌) (hH : H ∈ P.obj (op ⦋n + 1⦌))
    (h : ∀ c, A.δ c H = (SSet.yonedaEquiv (SSet.boundary.ι c ≫ y)).1) :
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫
      SSet.yonedaEquiv.symm (⟨H, hH⟩ : (P : SSet.{u}) _⦋n + 1⦌) = y :=
  SSet.boundary.hom_ext fun c => SSet.yonedaEquiv.injective
    ((yonedaEquiv_boundary_face (A := (P : SSet.{u})) c ⟨H, hH⟩).trans
      (Subtype.ext (p := fun x => x ∈ P.obj (op ⦋n⦌)) (h c)))

variable [Algebra ℚ k] (hq : ∀ a, DGModule.IsAcyclicSurjection (q a)) {W : SemifreeTuple k}

include hq in
/-- Values at one position with a property `P` that lie over the values of `x`. -/
theorem exists_restriction_values (n : ℕ) (ψ : (W.level (op ⦋n⦌)).alg ⟶
      ((restrictionTuple M).level (op ⦋n⦌)).alg)
    (x : W.level (op ⦋n⦌) ⟶ Y.level (op ⦋n⦌)) (hxψ : x.algHom = ψ ≫ formsMap φ (op ⦋n⦌))
    (j : Fin Y.index.card)
    (P : Gens (W.levelModule (op ⦋n⦌)) (fibre x.indexHom j) →
      (((restrictionTuple M).level (op ⦋n⦌)).obj j).carrier → Prop)
    (hP : ∀ i v {l : ℤ} (y : (restrictionTuple M).degreePart j l _⦋n⦌),
      HasNoFaces y → P i v → P i (v + y.1))
    (hstart : ∀ f, IsGradedMultilinear ψ.hom (W.level (op ⦋n⦌)).obj (fibre x.indexHom j)
        (((restrictionTuple M).level (op ⦋n⦌)).obj j) 0 0 f →
      ∀ i, (∀ l, Gens.rank l < Gens.rank i → P l (f (genTuple l))) →
      ∃ v ∈ (((restrictionTuple M).level (op ⦋n⦌)).obj j).deg
          (∑ a : fibre x.indexHom j, (W.levelModule (op ⦋n⦌) a.1).degree (i a)),
        P i v ∧ restrictionLevel φ M q _ j v = (x.maps j).toFun (genTuple i) ∧
        ∀ h, HasNoFaces (A := (restrictionTuple M).degreePart j
            (∑ a : fibre x.indexHom j, (W.levelModule (op ⦋n⦌) a.1).degree (i a) - 1))
          (⟨prescribedBoundary f i - (((restrictionTuple M).level (op ⦋n⦌)).obj j).d v, h⟩ :
            (restrictionTuple M).degreePart j _ _⦋n⦌)) :
    ∃ g : MultilinearMap ψ.hom (W.level (op ⦋n⦌)).obj (fibre x.indexHom j)
        (((restrictionTuple M).level (op ⦋n⦌)).obj j),
      ∀ i, P i (g.toFun (genTuple i)) ∧
        restrictionLevel φ M q _ j (g.toFun (genTuple i)) = (x.maps j).toFun (genTuple i) := by
  have hQ := isLevelwiseMap_restrictionLevel φ M q j
  let d : SimplexCategoryᵒᵖ := op ⦋n⦌
  let N := ((restrictionTuple M).level d).obj j
  refine exists_multilinearMap_of_step (M := W.levelModule d) ψ.hom (fibre x.indexHom j) N
    (fun i v => P i v ∧ restrictionLevel φ M q d j v = (x.maps j).toFun (genTuple i)) ?_
  intro f hf i hlow hdz
  let z := prescribedBoundary f i
  obtain ⟨v₀, hv₀, hPv₀, hQv₀, he⟩ := hstart f hf i fun l hl => (hlow l hl).1
  have hQz : restrictionLevel φ M q d j z =
      ((Y.level d).obj j).d ((x.maps j).toFun (genTuple i)) :=
    hf.map_prescribedBoundary_eq_d (χ := (formsMap φ d).hom) (restrictionLevel φ M q d j)
      (hQ.mem d) (hQ.smul d) (x.maps j) (congrArg InducedCategory.Hom.hom hxψ) i
      fun l hl => (hlow l hl).2
  have hzm := hf.prescribedBoundary_mem i
  have hem := sub_mem hzm (N.d_mem hv₀)
  obtain ⟨y, hy₀, hQy, hdy⟩ := hQ.exists_faceless_primitive
    (restrictionMap_surjective φ M q (hq j)) (fun l => (hq j).2 l) n (x := ⟨_, hem⟩) (he hem)
    (by
      show restrictionLevel φ M q d j (z - N.d v₀) = 0
      rw [map_sub, hQz, hQ.comm_d, hQv₀]
      exact sub_self _)
    (by
      show N.d (z - N.d v₀) = 0
      rw [map_sub, show N.d z = 0 from hdz, N.d_d, sub_zero])
  refine ⟨v₀ + y.1, add_mem hv₀ (by simpa using y.2), ⟨hP i v₀ y hy₀ hPv₀, ?_⟩, ?_⟩
  · exact (map_add _ _ _).trans ((congrArg (_ + ·) hQy).trans ((add_zero _).trans hQv₀))
  · rw [map_add, hdy]
    exact add_sub_cancel _ _

include hq in
/-- A simplex of maps into `Y` lifts over a simplex of maps of algebras. -/
theorem exists_restriction_lift_zero
    (ψ : (SimplicialCategory.sHom (tensorForms W.alg.1) (tensorForms R.1)).obj (op ⦋0⦌))
    (x : (SimplicialCategory.sHom W.forms Y.forms).obj (op ⦋0⦌))
    (hxψ : ∀ m θ, (x.app m θ).algHom = ψ.app m θ ≫ formsMap φ m) :
    ∃ H : (SimplicialCategory.sHom W.forms (restrictionTuple M).forms).obj (op ⦋0⦌),
      (algebraPart W (restrictionTuple M)).app _ H = ψ ∧
        H.app _ (𝟙 _) ≫ restrictionLevelHom φ M q _ = x.app _ (𝟙 _) := by
  let d : SimplexCategoryᵒᵖ := op ⦋0⦌
  let α := (x.app d (𝟙 d)).indexHom
  have key := fun j => exists_restriction_values φ M q hq 0 (ψ.app d (𝟙 d)) (x.app d (𝟙 d))
    (hxψ d (𝟙 d)) j (fun _ _ => True) (fun _ _ _ _ _ _ => trivial) fun f _ i _ => by
      obtain ⟨v, hv, hQv⟩ := (isLevelwiseMap_restrictionLevel φ M q j).exists_preimage
        (restrictionMap_surjective φ M q (hq j)) 0
        ((congrArg (fun D => ((x.app d (𝟙 d)).maps j).toFun (genTuple i) ∈
          ((Y.level d).obj j).deg D) (sum_degree_genTuple (M := W.levelModule d) i)).mp
            (((x.app d (𝟙 d)).maps j).mem' (genTuple i)))
      exact ⟨v, hv, trivial, hQv, fun _ => trivial⟩
  choose g hg using key
  obtain ⟨H, hHA, hHG⟩ := exists_tupleSimplex ψ
    (⟨ψ.app d (𝟙 d), α, g⟩ : W.level d ⟶ (restrictionTuple M).level d) rfl
  refine ⟨H, hHA, ?_⟩
  rw [hHG]
  refine W.hom_ext_gen (hxψ d (𝟙 d)).symm (Category.comp_id α) fun j => ?_
  have hS : ∀ T : Finset (Fin W.index.card), T = fibre α j → ∀ i : Gens (W.levelModule d) T,
      restrictionLevel φ M q d j ((g j).toFun (genTuple i)) =
        ((x.app d (𝟙 d)).maps j).toFun (genTuple i) := by
    rintro T rfl i
    exact (hg j i).2
  exact fun i => (comp_restrictionLevelHom_maps φ M q _ j _).trans
    (hS _ (congrArg (fun a => fibre a j) (Category.comp_id α)) i)

include hq in
/-- A simplex of maps into `Y` lifts with given faces over a simplex of maps of algebras. -/
theorem exists_restriction_lift_succ {n : ℕ}
    (ψ : (SimplicialCategory.sHom (tensorForms W.alg.1) (tensorForms R.1)).obj (op ⦋n + 1⦌))
    (x : (SimplicialCategory.sHom W.forms Y.forms).obj (op ⦋n + 1⦌))
    (hxψ : ∀ m θ, (x.app m θ).algHom = ψ.app m θ ≫ formsMap φ m)
    (F : Fin (n + 2) → (SimplicialCategory.sHom W.forms (restrictionTuple M).forms).obj (op ⦋n⦌))
    (hA : ∀ c, (algebraPart W (restrictionTuple M)).app _ (F c) =
      (SimplicialCategory.sHom (tensorForms W.alg.1) (tensorForms R.1)).δ c ψ)
    (hx : ∀ c, (F c).app _ (𝟙 _) ≫ restrictionLevelHom φ M q _ =
      ((SimplicialCategory.sHom W.forms Y.forms).δ c x).app _ (𝟙 _))
    (hF : ∀ (a b : Fin (n + 2)) {d' : SimplexCategoryᵒᵖ} (θ θ' : op ⦋n⦌ ⟶ d'),
      (SimplexCategory.δ a).op ≫ θ = (SimplexCategory.δ b).op ≫ θ' →
        (SimplicialCategory.sHom W.forms (restrictionTuple M).forms).map θ (F a) =
          (SimplicialCategory.sHom W.forms (restrictionTuple M).forms).map θ' (F b)) :
    ∃ H : (SimplicialCategory.sHom W.forms (restrictionTuple M).forms).obj (op ⦋n + 1⦌),
      (algebraPart W (restrictionTuple M)).app _ H = ψ ∧
        H.app _ (𝟙 _) ≫ restrictionLevelHom φ M q _ = x.app _ (𝟙 _) ∧
        ∀ c, (SimplicialCategory.sHom W.forms (restrictionTuple M).forms).δ c H = F c := by
  let X := restrictionTuple M
  let E : SSet.{u} := SimplicialCategory.sHom W.forms X.forms
  let d : SimplexCategoryᵒᵖ := op ⦋n + 1⦌
  let δ (c : Fin (n + 2)) : d ⟶ op ⦋n⦌ := (SimplexCategory.δ c).op
  let α := (x.app d (𝟙 d)).indexHom
  have hI : ∀ c, ((F c).app (op ⦋n⦌) (𝟙 _)).indexHom = α := by
    intro c
    refine (Category.comp_id _).symm.trans ((congrArg ModuleTuple.Hom.indexHom (hx c)).trans ?_)
    refine Eq.trans ?_ (indexHom_restrict k x (𝟙 d) (δ c))
    exact congrArg (fun η => (x.app (op ⦋n⦌) η).indexHom)
      ((Category.comp_id (δ c)).trans (Category.id_comp (δ c)).symm)
  let val (j : Fin Y.index.card) (c : Fin (n + 2))
      (i : Gens (W.levelModule d) (fibre α j)) : ((X.level (op ⦋n⦌)).obj j).carrier :=
    (((F c).app (op ⦋n⦌) (𝟙 _)).maps j).toFun (genTuple (M := W.levelModule (op ⦋n⦌)) i)
  have hQval : ∀ j c i, restrictionLevel φ M q (op ⦋n⦌) j (val j c i) =
      Y.restrict (δ c) j (((x.app d (𝟙 d)).maps j).toFun (genTuple i)) := fun j c i =>
    ((comp_restrictionLevelHom_maps φ M q ((F c).app (op ⦋n⦌) (𝟙 _)) j _).symm.trans
      (congrArg (fun G : W.level (op ⦋n⦌) ⟶ Y.level (op ⦋n⦌) =>
        (G.maps j).toFun (genTuple (M := W.levelModule (op ⦋n⦌)) i)) (hx c))).trans
      (restrict_value_genTuple x (δ c) j i).symm
  have key : ∀ j : Fin Y.index.card,
      ∃ g : MultilinearMap (ψ.app d (𝟙 d)).hom (W.level d).obj (fibre α j) ((X.level d).obj j),
        ∀ i, (∀ c, X.restrict (δ c) j (g.toFun (genTuple i)) = val j c i) ∧
          restrictionLevel φ M q d j (g.toFun (genTuple i)) =
            ((x.app d (𝟙 d)).maps j).toFun (genTuple i) := by
    intro j
    refine exists_restriction_values φ M q hq (n + 1) (ψ.app d (𝟙 d)) (x.app d (𝟙 d))
      (hxψ d (𝟙 d)) j (fun i v => ∀ c, X.restrict (δ c) j v = val j c i) ?_ ?_
    · intro i v l y hy hv c
      rw [map_add, hv c, show X.restrict (δ c) j y.1 = 0 from
        congrArg Subtype.val (hasNoFaces_succ_iff.1 hy c), add_zero]
    intro f hf i hlow
    let D : ℤ := ∑ a : fibre α j, (W.levelModule d a.1).degree (i a)
    have hval : ∀ c, val j c i ∈ ((X.level (op ⦋n⦌)).obj j).deg D := by
      intro c
      have h := (((F c).app (op ⦋n⦌) (𝟙 _)).maps j).mem'
        (genTuple (M := W.levelModule (op ⦋n⦌)) i)
      have e : ∑ a ∈ fibre ((F c).app (op ⦋n⦌) (𝟙 _)).indexHom j,
          (genTuple (M := W.levelModule (op ⦋n⦌)) i a).degree = D :=
        (congrArg (fun γ : W.index ⟶ Y.index => ∑ a ∈ fibre γ j,
          (genTuple (M := W.levelModule (op ⦋n⦌)) i a).degree) (hI c)).trans
          (sum_degree_genTuple _)
      exact e ▸ h
    let faces : Fin (n + 2) → X.degreePart j D _⦋n⦌ := fun c => ⟨val j c i, hval c⟩
    have hsph : IsSphere faces := isSphere_of_map_eq fun a b d' θ θ' h => Subtype.ext
      ((restrict_value_genTuple (F a) θ j i).trans ((congrArg (fun K : E.obj d' =>
        ((K.app _ (𝟙 _)).maps j).toFun (genTuple (M := W.levelModule d') i)) (hF a b θ θ' h)).trans
          (restrict_value_genTuple (F b) θ' j i).symm))
    have hxm : ((x.app d (𝟙 d)).maps j).toFun (genTuple i) ∈ ((Y.level d).obj j).deg D :=
      (congrArg (fun l => ((x.app d (𝟙 d)).maps j).toFun (genTuple i) ∈
        ((Y.level d).obj j).deg l) (sum_degree_genTuple (M := W.levelModule d) i)).mp
          (((x.app d (𝟙 d)).maps j).mem' (genTuple i))
    obtain ⟨v, hv, hvf⟩ := (isLevelwiseMap_restrictionLevel φ M q j).exists_preimage_faces
      (restrictionMap_surjective φ M q (hq j)) hsph (w := ⟨_, hxm⟩)
      (fun c => Subtype.ext (hQval j c i))
    refine ⟨v.1, v.2, fun c => congrArg Subtype.val (hvf c), congrArg Subtype.val hv,
      fun h => hasNoFaces_succ_iff.2 fun c => Subtype.ext ?_⟩
    show X.restrict (δ c) j (prescribedBoundary f i - ((X.level d).obj j).d v.1) = 0
    rw [map_sub, X.restrict_d, show X.restrict (δ c) j v.1 = val j c i from
      congrArg Subtype.val (hvf c), sub_eq_zero]
    refine W.restrict_prescribedBoundary X (δ c) (ψ.app d (𝟙 d)) ((F c).app (op ⦋n⦌) (𝟙 _)) ?_ j
      (congrArg (fun γ => fibre γ j) (hI c)) hf i fun l hl => hlow l hl c
    have h1 : ((F c).app (op ⦋n⦌) (𝟙 _)).algHom = ψ.app (op ⦋n⦌) (δ c ≫ 𝟙 _) :=
      congrArg (fun K => K.app (op ⦋n⦌) (𝟙 _)) (hA c)
    have h2 : (tensorForms W.alg.1).map (δ c) ≫ ψ.app (op ⦋n⦌) (𝟙 d ≫ δ c) =
        ψ.app d (𝟙 d) ≫ (tensorForms R.1).map (δ c) := ψ.naturality (δ c) (𝟙 d)
    rw [Category.id_comp] at h2
    rw [Category.comp_id] at h1
    rw [h1]
    exact h2
  choose g hg using key
  obtain ⟨H, hHA, hHG⟩ := exists_tupleSimplex ψ
    (⟨ψ.app d (𝟙 d), α, g⟩ : W.level d ⟶ X.level d) rfl
  refine ⟨H, hHA, ?_, fun c => ?_⟩
  · rw [hHG]
    refine W.hom_ext_gen (hxψ d (𝟙 d)).symm (Category.comp_id α) fun j => ?_
    have hS : ∀ T : Finset (Fin W.index.card), T = fibre α j → ∀ i : Gens (W.levelModule d) T,
        restrictionLevel φ M q d j ((g j).toFun (genTuple i)) =
          ((x.app d (𝟙 d)).maps j).toFun (genTuple i) := by
      rintro T rfl i
      exact (hg j i).2
    exact fun i => (comp_restrictionLevelHom_maps φ M q _ j _).trans
      (hS _ (congrArg (fun a => fibre a j) (Category.comp_id α)) i)
  have hidx : ((E.map (δ c) H).app (op ⦋n⦌) (𝟙 _)).indexHom = α := by
    refine Eq.trans ?_ (congrArg ModuleTuple.Hom.indexHom hHG)
    refine Eq.trans ?_ (indexHom_restrict k H (𝟙 d) (δ c))
    exact congrArg (fun η => (H.app (op ⦋n⦌) η).indexHom)
      ((Category.comp_id (δ c)).trans (Category.id_comp (δ c)).symm)
  refine tupleSimplex_ext ?_ (W.hom_ext_gen ?_ (hidx.trans (hI c).symm) fun l i => ?_)
  · rw [hA c]
    exact (NatTrans.naturality_apply (algebraPart W X) (δ c) H).trans
      (congrArg _ hHA)
  · refine Eq.trans ?_ (congrArg (fun K => K.app (op ⦋n⦌) (𝟙 _)) (hA c)).symm
    exact congrArg (fun K => K.app (op ⦋n⦌) (δ c ≫ 𝟙 _)) hHA
  · have hS : ∀ T : Finset (Fin W.index.card), T = fibre α l →
        ∀ i : Gens (W.levelModule (op ⦋n⦌)) T,
          (((E.map (δ c) H).app (op ⦋n⦌) (𝟙 _)).maps l).toFun (genTuple i) =
            (((F c).app (op ⦋n⦌) (𝟙 _)).maps l).toFun (genTuple i) := by
      rintro T rfl i
      refine (restrict_value_genTuple H (δ c) l i).symm.trans ?_
      rw [hHG]
      exact (hg l i).1 c
    exact hS _ (congrArg (fun a => fibre a l) hidx) i

omit [Algebra ℚ k] in
/-- A lift of the top simplex composed with the map of tuples is the given simplex. -/
theorem sComp_restrictionHom_eq {W : SemifreeTuple k} {d : SimplexCategoryᵒᵖ}
    (H : (SimplicialCategory.sHom (C := (moduleTuples k).Obj) W (restrictionTuple M)).obj d)
    (x : (SimplicialCategory.sHom (C := (moduleTuples k).Obj) W Y).obj d)
    (hA : ∀ m θ, (x.1.app m θ).algHom = (H.1.app m θ).algHom ≫ formsMap φ m)
    (h : H.1.app d (𝟙 d) ≫ restrictionLevelHom φ M q d = x.1.app d (𝟙 d)) :
    CoherentNerve.sComp H (CoherentNerve.constSimplex (restrictionHom φ M q) d) = x :=
  Subtype.ext (tupleSimplex_ext (Functor.functorHom_ext fun m θ => (hA m θ).symm) h)

include hq in
/-- Composition with the map of tuples has the relative lifting property over algebras. -/
theorem isLiftingCoCartesianRel_restrictionHom :
    CoherentNerve.IsLiftingCoCartesianRel
      (CoherentNerve.oppositeFunctor (moduleTuplesToAlgebras k)) (restrictionHom φ M q).op := by
  refine CoherentNerve.isLiftingCoCartesianRel_of_boundary_lift _ _
    fun Z n y₀ x g hxg hy₀g hy₀x => ?_
  let W : SemifreeTuple k := Z.unop
  let X : SemifreeTuple k := restrictionTuple M
  let tx : (tupleMaps W Y : SSet.{u}) _⦋n⦌ := x
  let tg : (mapsUnderForms W.alg.1 R.1 : SSet.{u}) _⦋n⦌ := g
  let y₁ : (∂Δ[n] : SSet.{u}) ⟶ (tupleMaps W X : SSet.{u}) := y₀
  have hxψ : ∀ m θ, (tx.1.app m θ).algHom = tg.1.app m θ ≫ formsMap φ m := fun m θ =>
    congrArg (fun K : (mapsUnderForms W.alg.1 Y.alg.1 : SSet.{u}) _⦋n⦌ => K.1.app m θ) hxg
  suffices h : ∃ H : (SimplicialCategory.sHom W.forms X.forms).obj (op ⦋n⦌),
      (algebraPart W X).app _ H = tg.1 ∧
        H.app _ (𝟙 _) ≫ restrictionLevelHom φ M q _ = tx.1.app _ (𝟙 _) ∧
        ∀ hH, (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫
          SSet.yonedaEquiv.symm (⟨H, hH⟩ : (tupleMaps W X : SSet.{u}) _⦋n⦌) = y₁ by
    obtain ⟨H, hHA, hHe, hHb⟩ := h
    have hH : H ∈ (tupleMaps W X).obj (op ⦋n⦌) := by
      change (algebraPart W X).app _ H ∈ (mapsUnderForms W.alg.1 R.1).obj _
      rw [hHA]
      exact tg.2
    refine ⟨⟨H, hH⟩, hHb hH, Subtype.ext hHA, ?_⟩
    refine (CoherentNerve.sComp_constSimplex_op (restrictionHom φ M q) Z _).trans ?_
    refine sComp_restrictionHom_eq φ M q (W := W) ⟨H, hH⟩ tx ?_ ?_
    · intro m θ
      have e : tg.1.app m θ = (H.app m θ).algHom :=
        (congrArg (fun K : (SimplicialCategory.sHom (tensorForms W.alg.1) (tensorForms R.1)).obj
          (op ⦋n⦌) => K.app m θ) hHA).symm
      exact (hxψ m θ).trans (congrArg (fun r : (W.level m).alg ⟶ (X.level m).alg =>
        r ≫ formsMap φ m) e)
    · exact hHe
  cases n with
  | zero =>
    obtain ⟨H, hHA, hHe⟩ := exists_restriction_lift_zero φ M q hq tg.1 tx.1 hxψ
    exact ⟨H, hHA, hHe, fun _ => SSet.boundary.hom_ext₀⟩
  | succ n =>
    let F₁ (c : Fin (n + 2)) : (tupleMaps W X : SSet.{u}) _⦋n⦌ :=
      SSet.yonedaEquiv (SSet.boundary.ι c ≫ y₁)
    have hA : ∀ c, (algebraPart W X).app _ (F₁ c).1 =
        (SimplicialCategory.sHom (tensorForms W.alg.1) (tensorForms R.1)).δ c tg.1 := by
      intro c
      have e := congrArg (fun u : (∂Δ[n + 1] : SSet.{u}) ⟶
        (mapsUnderForms W.alg.1 R.1 : SSet.{u}) =>
          (SSet.yonedaEquiv (SSet.boundary.ι c ≫ u)).1) hy₀g
      exact e.trans (congrArg Subtype.val (yonedaEquiv_boundary_face c tg))
    have hx : ∀ c, (F₁ c).1.app _ (𝟙 _) ≫ restrictionLevelHom φ M q _ =
        ((SimplicialCategory.sHom W.forms Y.forms).δ c tx.1).app _ (𝟙 _) := by
      intro c
      have e := congrArg (fun u : (∂Δ[n + 1] : SSet.{u}) ⟶ (tupleMaps W Y : SSet.{u}) =>
          (SSet.yonedaEquiv (SSet.boundary.ι c ≫ u)).1.app (op ⦋n⦌) (𝟙 _)) hy₀x
      exact e.trans (congrArg (fun K : (tupleMaps W Y : SSet.{u}) _⦋n⦌ => K.1.app _ (𝟙 _))
        (yonedaEquiv_boundary_face c tx))
    have hF : ∀ (a b : Fin (n + 2)) {d' : SimplexCategoryᵒᵖ} (θ θ' : op ⦋n⦌ ⟶ d'),
        (SimplexCategory.δ a).op ≫ θ = (SimplexCategory.δ b).op ≫ θ' →
          (SimplicialCategory.sHom W.forms X.forms).map θ (F₁ a).1 =
            (SimplicialCategory.sHom W.forms X.forms).map θ' (F₁ b).1 := by
      intro a b d' θ θ' h
      exact congrArg Subtype.val (map_boundary_face y₁ a b θ θ' h)
    obtain ⟨H, hHA, hHe, hHF⟩ := exists_restriction_lift_succ φ M q hq tg.1 tx.1 hxψ
      (fun c => (F₁ c).1) hA hx hF
    exact ⟨H, hHA, hHe, fun hH => boundary_comp_eq y₁ H hH hHF⟩

end DerivedGeometry
