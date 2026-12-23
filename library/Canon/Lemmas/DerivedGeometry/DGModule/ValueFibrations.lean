import Canon.Lemmas.DerivedGeometry.DGModule.Recursion
import Canon.Lemmas.DerivedGeometry.DGModule.ValueSpaces
import Canon.Lemmas.HigherCat.CoherentExhaust

/-!
# Base change of values along an acyclic surjection

Along a surjection of commutative dg algebras with acyclic kernel the base change of the values
of a semifree module is a trivial fibration: a sphere of values with a filler downstairs lifts
generator by generator, and the differential of the lift is removed inside the common kernel of
the surjection and the faces.

## Main results

* `DerivedGeometry.DGModule.rlp_valuePush`: the trivial fibration.
* `DerivedGeometry.DGModule.rlp_valueChange`: the same for the change along a map under the
  ground algebra.
-/

universe u w

open CategoryTheory Opposite Simplicial DirectSum

noncomputable section

namespace DerivedGeometry

/-- A simultaneous preimage of values on the generators can be chosen a cycle, if the common
kernel of the maps is acyclic and the differential of every preimage lies in it. -/
theorem SemifreeModule.exists_cycle_lift {k : Type u} [CommRing k] {A : DGAlgCat.{u} k}
    (M : SemifreeModule A) {J : Type w} {B : J → DGAlgCat.{u} k} (χ : ∀ j, A ⟶ B j) {n : ℤ}
    (hA : ∀ (m : ℤ) (a : A.carrier), a ∈ A.deg (m - 1) → (∀ j, (χ j).toAlgHom a = 0) →
      A.d a = 0 → ∃ c ∈ A.deg m, (∀ j, (χ j).toAlgHom c = 0) ∧ A.d c = a)
    (y : ∀ j, M.basis → (B j).carrier) (s : Finset M.basis) (hs : ∀ i ∉ s, ∀ j, y j i = 0)
    (hpre : ∀ i ∈ s, ∃ a ∈ A.deg (n - M.degree i), ∀ j, (χ j).toAlgHom a = y j i)
    (hd : ∀ x : M.basis →₀ A.carrier, (∀ i j, (χ j).toAlgHom (x i) = y j i) →
      ∀ i j, (χ j).toAlgHom (SemifreeModule.extendD A M.differential x i) = 0) :
    ∃ x ∈ M.degSubgroup n, (∀ i j, (χ j).toAlgHom (x i) = y j i) ∧
      SemifreeModule.extendD A M.differential x = 0 := by
  classical
  let a : M.basis → A.carrier := fun i => if hi : i ∈ s then (hpre i hi).choose else 0
  let x₀ : M.basis →₀ A.carrier := Finsupp.onFinset s a fun i hi => by
    by_contra h
    exact hi (dif_neg h)
  have hx₀ : ∀ i, x₀ i ∈ A.deg (n - M.degree i) ∧ ∀ j, (χ j).toAlgHom (x₀ i) = y j i := by
    intro i
    change a i ∈ _ ∧ ∀ j, (χ j).toAlgHom (a i) = _
    by_cases hi : i ∈ s
    · simp only [a, dif_pos hi]
      exact (hpre i hi).choose_spec
    · simp only [a, dif_neg hi]
      exact ⟨zero_mem _, fun j => (map_zero _).trans (hs i hi j).symm⟩
  obtain ⟨z, hz, hz₀, hdz⟩ := M.exists_kernel_primitive χ hA
    (M.extendD_mem fun i => (hx₀ i).1) (hd x₀ fun i => (hx₀ i).2) (M.extendD_extendD x₀)
  refine ⟨x₀ - z, sub_mem (fun i => (hx₀ i).1) hz, fun i j => ?_, ?_⟩
  · rw [Finsupp.sub_apply, map_sub, (hx₀ i).2, hz₀, sub_zero]
  · rw [map_sub, hdz, sub_self]

namespace DGModule

variable {k : Type u} [CommRing k] {R S : CommDGAlgCat.{u} k} {M : SemifreeModule R.obj}
  {N : SemifreeModule S.obj}

/-- The map of simplicial sets of a map of values. -/
abbrev valueSet {M : SemifreeModule R.obj} {N : SemifreeModule S.obj}
    (F : valueSpace M ⟶ valueSpace N) :
    (valueSpace M ⋙ forget AddCommGrpCat.{u} : SSet.{u}) ⟶
      valueSpace N ⋙ forget AddCommGrpCat.{u} :=
  Functor.whiskerRight F (forget AddCommGrpCat.{u})

/-- A map of values lifts against monomorphisms once it is surjective on vertices and spheres of
values with a filler downstairs lift. -/
theorem rlp_valueSet {F : valueSpace M ⟶ valueSpace N}
    (h₀ : Function.Surjective (F.app (op ⦋0⦌)))
    (h : ∀ (n : ℕ) (w : (valueSpace N) _⦋n + 1⦌) (g : Fin (n + 2) → (valueSpace M) _⦋n⦌),
      IsSphere g → (∀ j, F.app _ (g j) = (valueSpace N).δ j w) →
      ∃ v, F.app _ v = w ∧ ∀ j, (valueSpace M).δ j v = g j) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (valueSet F) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  constructor
  intro b t sq
  cases n with
  | zero =>
    obtain ⟨v, hv⟩ := h₀ (SSet.yonedaEquiv t)
    refine CommSq.HasLift.mk'
      { l := SSet.yonedaEquiv.symm v
        fac_left := SSet.boundary.hom_ext₀
        fac_right := SSet.yonedaEquiv.injective ?_ }
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hv
  | succ n =>
    let g (j : Fin (n + 2)) : (valueSpace M) _⦋n⦌ :=
      SSet.yonedaEquiv (SSet.boundary.ι j ≫ b)
    obtain ⟨v, hv, hvg⟩ := h n (SSet.yonedaEquiv t) g
      (by
        cases n with
        | zero => trivial
        | succ m =>
          intro a c hac
          have h : SSet.stdSimplex.δ a ≫ SSet.boundary.ι c.succ ≫ b =
              SSet.stdSimplex.δ c ≫ SSet.boundary.ι a.castSucc ≫ b := by
            rw [← Category.assoc, ← Category.assoc]
            congr 1
            rw [← cancel_mono (SSet.boundary (m + 2)).ι, Category.assoc, Category.assoc,
              SSet.boundary.ι_ι, SSet.boundary.ι_ι]
            exact SSet.stdSimplex.δ_comp_δ hac
          have h' := congrArg SSet.yonedaEquiv h
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h'
          exact h')
      (fun j => by
        show (valueSet F).app _ (SSet.yonedaEquiv (SSet.boundary.ι j ≫ b)) = _
        rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, ← Category.assoc, SSet.boundary.ι_ι,
          SSet.stdSimplex.yonedaEquiv_δ_comp]
        rfl)
    refine CommSq.HasLift.mk'
      { l := SSet.yonedaEquiv.symm v
        fac_left := SSet.boundary.hom_ext fun j => SSet.yonedaEquiv.injective ?_
        fac_right := SSet.yonedaEquiv.injective ?_ }
    · rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply]
      exact hvg j
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hv

variable [Algebra ℚ k] {φ : R ⟶ S} (hsurj : Function.Surjective φ.hom.toAlgHom)
  (hker : ∀ a, φ.hom.toAlgHom a = 0 → R.obj.d a = 0 →
    ∃ c, φ.hom.toAlgHom c = 0 ∧ R.obj.d c = a)

/-- The basis elements on which one of finitely many combinations is non-zero. -/
theorem exists_support {ι : Type*} [Fintype ι] {J A : Type u} [Zero A] (x : ι → J →₀ A) :
    ∃ s : Finset J, ∀ i ∉ s, ∀ j, x j i = 0 := by
  classical
  exact ⟨Finset.univ.biUnion fun j => (x j).support, fun i hi j => Finsupp.notMem_support_iff.1
    fun h => hi (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h⟩)⟩

omit [Algebra ℚ k] in
include hsurj in
theorem exists_vertex_preimage {N : ℤ} {t : (levelAlg S (op ⦋0⦌)).carrier}
    (ht : t ∈ (levelAlg S (op ⦋0⦌)).deg N) :
    ∃ a ∈ (levelAlg R (op ⦋0⦌)).deg N,
      ((tensorFormsHom φ).app (op ⦋0⦌)).hom.toAlgHom a = t := by
  obtain ⟨s, hs⟩ := LinearMap.rTensor_surjective (PolynomialForm k 0)
    (g := φ.hom.toAlgHom.toLinearMap) hsurj (formsCoefficients S 0 t)
  obtain ⟨b, rfl⟩ := (formsCoefficients R 0).surjective s
  refine ⟨(decompose ((tensorForms R).obj (op ⦋0⦌)).obj.deg b N).1,
    (decompose ((tensorForms R).obj (op ⦋0⦌)).obj.deg b N).2, ?_⟩
  rw [CommDGAlgCat.map_decompose,
    (formsCoefficients S 0).injective ((formsCoefficients_tensorFormsHom φ b).trans hs),
    decompose_of_mem_same _ ht]

include hsurj hker in
theorem surjective_valuePush :
    Function.Surjective ((valuePush M φ).app (op ⦋0⦌)) := by
  intro w
  let y : M.basis →₀ (levelAlg S (op ⦋0⦌)).carrier := valueOf w
  obtain ⟨x, hx, hxy, hdx⟩ := (levelMod M (op ⦋0⦌)).exists_cycle_lift (n := (0 : ℤ))
    (B := fun _ : PUnit.{1} => levelAlg S (op ⦋0⦌))
    (fun _ => ((tensorFormsHom φ).app (op ⦋0⦌)).hom)
    (fun m b hb hb₀ hdb => by
      obtain ⟨c, hc, hfc, -, hdc⟩ :=
        exists_boundary_primitive φ hker hb (hb₀ PUnit.unit) trivial hdb
      exact ⟨c, hc, fun _ => hfc, hdc⟩)
    (fun _ i => y i) y.support (fun i hi _ => Finsupp.notMem_support_iff.1 hi)
    (fun i _ => (exists_vertex_preimage hsurj (valueOf_mem w i)).imp fun _ h =>
      ⟨h.1, fun _ => h.2⟩)
    (fun x hx i _ => by
      have e : pushLevel M φ (op ⦋0⦌) x = y := Finsupp.ext fun l => hx l PUnit.unit
      exact congrArg (fun z : M.basis →₀ _ => z i) ((pushLevel_d φ (op ⦋0⦌) x).trans
        ((congrArg _ e).trans (d_valueOf w))))
  refine ⟨homOfValue x hx hdx, ext_of_valueOf ((valueOf_valuePush φ _).trans ?_)⟩
  refine (congrArg (pushLevel M φ _) (valueOf_homOfValue (M := M) _ hx hdx)).trans ?_
  exact Finsupp.ext fun i => hxy i PUnit.unit

include hsurj hker in
theorem exists_valuePush_lift (n : ℕ) (w : (valueSpace (M.baseChange φ.hom)) _⦋n + 1⦌)
    (g : Fin (n + 2) → (valueSpace M) _⦋n⦌) (hg : IsSphere g)
    (hgw : ∀ j, (valuePush M φ).app _ (g j) = (valueSpace (M.baseChange φ.hom)).δ j w) :
    ∃ v, (valuePush M φ).app _ v = w ∧ ∀ j, (valueSpace M).δ j v = g j := by
  let δ (j : Fin (n + 2)) : op ⦋n + 1⦌ ⟶ op ⦋n⦌ := (SimplexCategory.δ j).op
  let B : Option (Fin (n + 2)) → DGAlgCat.{u} k := fun o =>
    o.elim (levelAlg S (op ⦋n + 1⦌)) fun _ => levelAlg R (op ⦋n⦌)
  let χ : ∀ o, levelAlg R (op ⦋n + 1⦌) ⟶ B o := fun o =>
    match o with
    | none => ((tensorFormsHom φ).app _).hom
    | some j => levelAlgMap R (δ j)
  let Y : M.basis →₀ (levelAlg S (op ⦋n + 1⦌)).carrier := valueOf w
  let X (j : Fin (n + 2)) : M.basis →₀ (levelAlg R (op ⦋n⦌)).carrier := valueOf (g j)
  let y : ∀ o, M.basis → (B o).carrier := fun o =>
    match o with
    | none => fun i => Y i
    | some j => fun i => X j i
  have hw : ∀ (j : Fin (n + 2)),
      pushLevel M φ _ (valueOf (g j)) = restrictLevel (δ j) (M.baseChange φ.hom) (valueOf w) :=
    fun j => (valueOf_valuePush φ (g j)).symm.trans
      ((congrArg valueOf (hgw j)).trans (valueOf_map (δ j) w))
  obtain ⟨s, hs⟩ := exists_support X
  classical
  let s' : Finset M.basis := s ∪ Y.support
  have hs' : ∀ i, i ∉ s' → i ∉ s ∧ i ∉ Y.support := fun i hi => by
    simpa only [s', Finset.mem_union, not_or] using hi
  obtain ⟨x, hx, hxy, hdx⟩ := (levelMod M (op ⦋n + 1⦌)).exists_cycle_lift χ (n := (0 : ℤ))
    (fun m b hb hb₀ hdb => by
      obtain ⟨c, hc, hfc, hjc, hdc⟩ := exists_boundary_primitive φ hker hb (hb₀ none)
        (fun j => (formsCoefficients_δ R j b).symm.trans
          ((congrArg (formsCoefficients R n) (hb₀ (some j))).trans (map_zero _))) hdb
      refine ⟨c, hc, fun o => ?_, hdc⟩
      cases o with
      | none => exact hfc
      | some j =>
        exact (formsCoefficients R n).injective ((formsCoefficients_δ R j c).trans
          ((hjc j).trans (map_zero _).symm)))
    y s' (fun i hi o => by
      cases o with
      | none => exact Finsupp.notMem_support_iff.1 (hs' i hi).2
      | some j => exact hs i (hs' i hi).1 j)
    (fun i _ => by
      obtain ⟨b, hb, hfb, hjb⟩ := exists_boundary_preimage φ hsurj (valueOf_mem w i)
        (x := fun j => ⟨X j i, valueOf_mem (g j) i⟩) (by
          cases n with
          | zero => trivial
          | succ m =>
            intro a c hac
            have e := congrArg valueOf (hg a c hac)
            exact Subtype.ext (congrArg (fun z : M.basis →₀ _ => z i)
              (((valueOf_map _ _).symm.trans e).trans (valueOf_map _ _))))
        (fun j => congrArg (fun z : M.basis →₀ _ => z i) (hw j))
      exact ⟨b, hb, fun o => by cases o; exacts [hfb, hjb _]⟩)
    (fun x hx i o => by
      cases o with
      | none =>
        have e : pushLevel M φ (op ⦋n + 1⦌) x = valueOf w := Finsupp.ext fun l => hx l none
        exact congrArg (fun z : M.basis →₀ _ => z i) ((pushLevel_d φ _ x).trans
          ((congrArg _ e).trans (d_valueOf w)))
      | some j =>
        have e : restrictLevel (δ j) M x = valueOf (g j) := Finsupp.ext fun l => hx l (some j)
        exact congrArg (fun z : M.basis →₀ _ => z i)
          ((M.baseChangeMap_d _ (constIncl_levelAlgMap (δ j)) x).trans
            ((congrArg _ e).trans (d_valueOf (g j)))))
  refine ⟨homOfValue x hx hdx, ext_of_valueOf ((valueOf_valuePush φ _).trans ?_),
    fun j => ext_of_valueOf ((valueOf_map _ _).trans ?_)⟩
  · refine (congrArg (pushLevel M φ _) (valueOf_homOfValue (M := M) _ hx hdx)).trans ?_
    exact Finsupp.ext fun i => hxy i none
  · refine (congrArg (restrictLevel (δ j) M) (valueOf_homOfValue (M := M) _ hx hdx)).trans ?_
    exact Finsupp.ext fun i => hxy i (some j)

include hsurj hker in
/-- **Base change of values along an acyclic surjection is a trivial fibration.** -/
theorem rlp_valuePush (M : SemifreeModule R.obj) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (valueSet (valuePush M φ)) :=
  rlp_valueSet (surjective_valuePush hsurj hker) (exists_valuePush_lift hsurj hker)

omit [Algebra ℚ k] in
/-- A levelwise bijective map of values lifts against monomorphisms. -/
theorem rlp_valueSet_of_bijective {F : valueSpace M ⟶ valueSpace N}
    (hF : ∀ d, Function.Bijective (F.app d)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (valueSet F) := by
  have : ∀ d, IsIso ((valueSet F).app d) := fun d => (isIso_iff_bijective _).2 (hF d)
  have := NatIso.isIso_of_isIso_app (valueSet F)
  exact fun _ _ _ _ => inferInstance

omit [Algebra ℚ k] in
/-- Bijections of levels that keep and reflect degree zero give bijections of values. -/
theorem bijective_valueTransform
    (F : ∀ d, (levelMod M d).toDGModule.carrier →+ (levelMod N d).toDGModule.carrier)
    (hmem : ∀ d {x}, x ∈ (levelMod M d).toDGModule.deg 0 →
      F d x ∈ (levelMod N d).toDGModule.deg 0)
    (hd : ∀ d x, F d ((levelMod M d).toDGModule.d x) = (levelMod N d).toDGModule.d (F d x))
    (hnat : ∀ {d e : SimplexCategoryᵒᵖ} (f : d ⟶ e) x,
      F e (restrictLevel f M x) = restrictLevel f N (F d x))
    (hF : ∀ d, Function.Bijective (F d))
    (hmem' : ∀ d x, F d x ∈ (levelMod N d).toDGModule.deg 0 → x ∈ (levelMod M d).toDGModule.deg 0)
    (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((valueTransform F hmem hd hnat).app d) := by
  refine ⟨fun g g' e => ext_of_valueOf ((hF d).1 ?_), fun g => ?_⟩
  · exact ((valueOf_valueTransform F hmem hd hnat g).symm.trans (congrArg valueOf e)).trans
      (valueOf_valueTransform F hmem hd hnat g')
  · obtain ⟨x, hx⟩ := (hF d).2 (valueOf g)
    refine ⟨homOfValue x (hmem' d x (hx.symm ▸ valueOf_mem g)) ((hF d).1 ?_), ext_of_valueOf ?_⟩
    · exact ((hd d x).trans ((congrArg _ hx).trans (d_valueOf g))).trans (map_zero (F d)).symm
    · exact (valueOf_valueTransform F hmem hd hnat _).trans
        ((congrArg (F d) (valueOf_homOfValue _ _ _)).trans hx)

section Iterated

variable {P : CommDGAlgCat.{u} k} (L : SemifreeModule P.obj) {f : P ⟶ R} {f' : P ⟶ S}
  (h : f ≫ φ = f')

/-- The levels of an iterated base change are those of the composite. -/
def iteratedLevel (d : SimplexCategoryᵒᵖ) :
    (levelMod ((L.baseChange f.hom).baseChange φ.hom) d).toDGModule.carrier →+
      (levelMod (L.baseChange f'.hom) d).toDGModule.carrier :=
  AddMonoidHom.id (L.basis →₀ (levelAlg S d).carrier)

omit [Algebra ℚ k] in
include h in
theorem iteratedLevel_d (d : SimplexCategoryᵒᵖ)
    (x : (levelMod ((L.baseChange f.hom).baseChange φ.hom) d).toDGModule.carrier) :
    iteratedLevel (f' := f') L d
        ((levelMod ((L.baseChange f.hom).baseChange φ.hom) d).toDGModule.d x) =
      (levelMod (L.baseChange f'.hom) d).toDGModule.d (iteratedLevel L d x) := by
  subst h
  exact congrArg (fun δ => SemifreeModule.extendD (levelAlg S d) δ
    (show L.basis →₀ (levelAlg S d).carrier from x)) (funext fun l => Finsupp.ext fun j => rfl)

omit [Algebra ℚ k] in
theorem iteratedLevel_mem (d : SimplexCategoryᵒᵖ)
    {x : (levelMod ((L.baseChange f.hom).baseChange φ.hom) d).toDGModule.carrier}
    (hx : x ∈ (levelMod ((L.baseChange f.hom).baseChange φ.hom) d).toDGModule.deg 0) :
    iteratedLevel (f' := f') L d x ∈ (levelMod (L.baseChange f'.hom) d).toDGModule.deg 0 :=
  fun i => hx i

omit [Algebra ℚ k] in
theorem iteratedLevel_natural {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (x : (levelMod ((L.baseChange f.hom).baseChange φ.hom) d).toDGModule.carrier) :
    iteratedLevel (f' := f') L e (restrictLevel θ ((L.baseChange f.hom).baseChange φ.hom) x) =
      restrictLevel θ (L.baseChange f'.hom) (iteratedLevel L d x) :=
  rfl

/-- Values in an iterated base change are values in the composite. -/
def valueIterated :
    valueSpace ((L.baseChange f.hom).baseChange φ.hom) ⟶ valueSpace (L.baseChange f'.hom) :=
  valueTransform (iteratedLevel L) (fun d {_} hx => iteratedLevel_mem L d hx) (iteratedLevel_d L h)
    (iteratedLevel_natural L)

omit [Algebra ℚ k] in
theorem valueOf_valueIterated {d : SimplexCategoryᵒᵖ}
    (g : LevelHom (SemifreeModule.unit S.obj) ((L.baseChange f.hom).baseChange φ.hom) d) :
    valueOf ((valueIterated L h).app d g) = iteratedLevel L d (valueOf g) :=
  valueOf_valueTransform (iteratedLevel L) (fun d {_} hx => iteratedLevel_mem L d hx)
    (iteratedLevel_d L h) (iteratedLevel_natural L) g

omit [Algebra ℚ k] in
theorem iteratedLevel_bijective (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (iteratedLevel (f := f) (f' := f') (φ := φ) L d) :=
  Function.bijective_id

omit [Algebra ℚ k] in
theorem mem_of_iteratedLevel_mem (d : SimplexCategoryᵒᵖ)
    (x : (levelMod ((L.baseChange f.hom).baseChange φ.hom) d).toDGModule.carrier)
    (hx : iteratedLevel (f' := f') L d x ∈ (levelMod (L.baseChange f'.hom) d).toDGModule.deg 0) :
    x ∈ (levelMod ((L.baseChange f.hom).baseChange φ.hom) d).toDGModule.deg 0 :=
  fun i => hx i

omit [Algebra ℚ k] in
theorem bijective_valueIterated (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((valueIterated L h).app d) :=
  bijective_valueTransform (iteratedLevel L) (fun d {_} hx => iteratedLevel_mem L d hx)
    (iteratedLevel_d L h) (iteratedLevel_natural L) (iteratedLevel_bijective L)
    (mem_of_iteratedLevel_mem L) d

omit [Algebra ℚ k] in
theorem valuePush_valueIterated :
    valuePush (L.baseChange f.hom) φ ≫ valueIterated L h = valueChange L φ h := by
  refine NatTrans.ext (funext fun d => ?_)
  ext g : 2
  refine ext_of_valueOf ((valueOf_valueIterated L h _).trans ?_)
  exact ((congrArg (iteratedLevel L d) (valueOf_valuePush φ g)).trans
    (valueOf_valueChange L φ h g).symm)

end Iterated

include hsurj hker in
/-- The change of values along an acyclic surjection under an algebra is a trivial fibration. -/
theorem rlp_valueChange {P : CommDGAlgCat.{u} k} (L : SemifreeModule P.obj) {f : P ⟶ R}
    {f' : P ⟶ S} (h : f ≫ φ = f') :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (valueSet (valueChange L φ h)) := by
  rw [← valuePush_valueIterated L h]
  exact MorphismProperty.comp_mem _ _ _ (rlp_valuePush hsurj hker (L.baseChange f.hom))
    (rlp_valueSet_of_bijective (bijective_valueIterated L h))

end DGModule

end DerivedGeometry

end
