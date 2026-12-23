import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner

/-!
# The unit generates the modules

A property of modules over a semifree algebra that holds at the unit and is closed under small
colimits and fibres holds at the shifts of the unit: the cone of the identity is a zero object
and the quotient of it by the cells of a shift is the next shift.  When the shifts are compact,
closing them under finite colimits shows that every module is a small colimit of modules with
the property.

## Main results

* `DerivedGeometry.of_shifted`: properties closed under colimits pass to shifts.
* `DerivedGeometry.shift_unit_of_closed`: the shifts of the unit have the property.
* `DerivedGeometry.forall_of_unitObject_of_closed`: so does every module.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory Limits SSet InfinityCat

attribute [local instance 2000] Preorder.smallCategory

namespace CoherentNerve

/-- The edge of a morphism, between the vertices of its ends. -/
theorem exists_edge_of_morphism {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C]
    {x y : C} (f : x ⟶ y) :
    ∃ e : Edge (vertexOf x) (vertexOf y),
      e.edge = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
  ⟨Edge.mk ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (((SSet.δ_naturality_apply (ofNerve C) (1 : Fin 2) _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))).trans (eq_vertexOf_obj _))
    (((SSet.δ_naturality_apply (ofNerve C) (0 : Fin 2) _).symm.trans
      (congrArg _ (ComposableArrows.ext₀ rfl))).trans (eq_vertexOf_obj _)), rfl⟩

end CoherentNerve

namespace DerivedGeometry

/-- The cone of the identity of a module without differential is contractible. -/
theorem SemifreeModule.quasiIsomorphisms_cone_id {k : Type u} [CommRing k] {A : DGAlgCat.{u} k}
    (L : SemifreeModule A) (hL : ∀ i, L.differential i = 0) {Z : SemifreeModule A}
    [IsEmpty Z.basis] :
    DGModule.quasiIsomorphisms A (0 : (cone (𝟙 L.toDGModule)).toDGModule ⟶ Z.toDGModule) := by
  let K := cone (𝟙 L.toDGModule)
  let v : L.basis ⊕ L.basis → K.toDGModule.carrier :=
    Sum.elim (fun l => (Finsupp.single (Sum.inr l) (1 : A.carrier) :
      L.basis ⊕ L.basis →₀ A.carrier)) fun _ => 0
  let H : K.toDGModule.carrier →+ K.toDGModule.carrier :=
    (Finsupp.linearCombination A.carrier v).toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom (Twist.twist A))
  refine DGModule.quasiIsomorphisms_of_chainHomotopy _ 0
    (Z.hom_ext fun i => isEmptyElim (α := Z.basis) i) H (fun n x hx => ?_) fun x => ?_
  · show Finsupp.linearCombination A.carrier v
      (Finsupp.mapRange (Twist.twist A) (map_zero _) x) ∈ _
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine sum_mem fun p _ => ?_
    have hv : v p ∈ K.toDGModule.deg (K.degree p + 1) := by
      rcases p with l | l
      · exact K.gen_mem (Sum.inr l : L.basis ⊕ L.basis)
      · exact zero_mem _
    have := K.toDGModule.smul_mem (Twist.twist_mem (hx p)) hv
    rwa [show n - K.degree p + (K.degree p + 1) = n + 1 by ring] at this
  refine (d_linearCombination_twist (M := K) (P := K.toDGModule) v x).trans ?_
  refine Eq.trans (LinearMap.congr_fun (g := (LinearMap.id : K.toDGModule.carrier →ₗ[A.carrier] _))
    (Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_) x) (sub_zero x).symm
  refine (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans ?_)
  show _ = (K.gen p).val
  rcases p with l | l
  · refine (congrArg₂ (α := K.toDGModule.carrier) (β := K.toDGModule.carrier) (· + ·)
      (K.d_gen (Sum.inr l : L.basis ⊕ L.basis))
      (?_ : _ = (0 : K.toDGModule.carrier))).trans ((add_zero _).trans ?_)
    · show Finsupp.linearCombination A.carrier v (Finsupp.mapRange (Twist.twist A) (map_zero _)
        (Finsupp.mapDomain Sum.inl (L.differential l))) = 0
      rw [hL, Finsupp.mapDomain_zero, Finsupp.mapRange_zero, map_zero]
    · show Finsupp.mapDomain Sum.inl (L.gen l).val - coneShift (N := L) (L.differential l) =
        (Finsupp.single (Sum.inl l) 1 : L.basis ⊕ L.basis →₀ A.carrier)
      rw [hL, map_zero, sub_zero, gen_val, Finsupp.mapDomain_single]
  · refine (congrArg₂ (α := K.toDGModule.carrier) (β := K.toDGModule.carrier) (· + ·)
      (map_zero K.toDGModule.d) (?_ : _ = (K.gen (Sum.inr l : L.basis ⊕ L.basis)).val)).trans
        (zero_add _)
    show Finsupp.linearCombination A.carrier v (Finsupp.mapRange (Twist.twist A) (map_zero _)
      (Finsupp.mapDomain Sum.inl (L.gen l).val - coneShift (N := L) (L.differential l))) = _
    rw [hL, map_zero, sub_zero, gen_val, Finsupp.mapDomain_single, Finsupp.mapRange_single,
      Twist.twist_apply (SetLike.one_mem_graded A.deg), Int.negOnePow_zero, Units.val_one, one_smul,
      Finsupp.linearCombination_single, one_smul]
    rfl

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (P : (moduleCategory R) _⦋0⦌ → Prop)
  (hcolim : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)) (p : K ⟶ moduleCategory R)
    (c : (coconeSpace p) _⦋0⦌), (∀ v : K _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c →
      P (coconeApex c))
  (hfib : ∀ (a b z y : (moduleCategory R) _⦋0⦌) (f'' : Edge a z) (g : Edge z y) (g'' : Edge a b)
    (f : Edge b y) (h : Edge a y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
      SSet.IsZeroVertex (moduleCategory R) z → SSet.IsPullbackSquare τ₁ τ₂ → P b → P y → P a)

omit [CharZero k] in
include hcolim in
/-- A colimit of modules with the property has it. -/
theorem of_isColimitCocone {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n))
    {h : K ⊗ Δ[1] ⟶ moduleCategory R} {x : (moduleCategory R) _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h x) (hv : ∀ v, P ((ι₀ ≫ h).app _ v)) : P x := by
  have := quasicategory_moduleCategory R
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ha ▸ hcolim K hK _ c hv hh.sset

omit [CharZero k] in
include hcolim in
/-- A zero object has the property. -/
theorem of_isZeroVertex {x : (moduleCategory R) _⦋0⦌}
    (hx : SSet.IsZeroVertex (moduleCategory R) x) : P x := by
  have := quasicategory_moduleCategory R
  let K : SSet.{u + 1} := (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)
  have : IsEmpty (K _⦋0⦌) := ⟨fun v => v.2.elim⟩
  have : IsEmpty ((K ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (K _⦋0⦌ × (Δ[1] : SSet.{u + 1}) _⦋0⦌))
  obtain ⟨h⟩ := nonempty_hom_of_isEmpty (X := K ⊗ Δ[1]) (moduleCategory R)
  exact of_isColimitCocone P hcolim (fun n => small_of_injective (f := fun v : K.obj n =>
      (PUnit.unit : PUnit.{u + 1})) fun v => v.2.elim)
    ((isColimitCocone_iff_isStronglyInitial_of_isEmpty h x).2
      (isStronglyInitial_of_isHomInitial hx.1)) fun v => v.2.elim

omit [CharZero k] in
/-- The corner of the square of a strict square of modules. -/
theorem moduleSquare_vertex (S : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj) (a b : Fin 2) :
    (CoherentNerve.strictSquare S ≫ (moduleNerveIso R).hom).app _ (unitSquareVertex a b) =
      moduleObject R (S.obj (a, b)) :=
  (congrArg ((toModuleCategory R).app (op ⦋0⦌)) (CoherentNerve.eq_vertexOf_obj _)).trans
    (toModuleCategory_vertexOf _)

omit [CharZero k] in
include hcolim in
/-- The end of a pushout square has the property if the three other corners have it. -/
theorem of_isPushoutSquare (z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R)
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hv : ∀ a b : Fin 2, (a, b) ≠ (1, 1) → P (z.app _ (unitSquareVertex a b))) :
    P (z.app _ (unitSquareVertex 1 1)) := by
  have := quasicategory_moduleCategory R
  refine of_isColimitCocone P hcolim (fun n => small_of_injective
      (f := fun x : (Λ[2, 0] : SSet.{u + 1}).obj n => stdSimplex.objEquiv x.1)
      fun x y h => Subtype.ext (stdSimplex.objEquiv.injective h))
    ((isPushoutSquare_iff_isColimitCocone z).1 hz) fun v => ?_
  obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ : (∃ t, horn₂₀.ι₀₁.app _ t = v) ∨ ∃ t, horn₂₀.ι₀₂.app _ t = v := by
    obtain ⟨(_ | _ | _), t, ht⟩ := Types.jointly_surjective_of_isColimit
      (horn₂₀.isPushout.{u + 1}.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))).isColimit v
    · exact Or.inl ⟨_, ht⟩
    · exact Or.inl ⟨t, ht⟩
    · exact Or.inr ⟨t, ht⟩
  · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have e := congrArg (fun φ : (Δ[1] : SSet.{u + 1}) ⟶ moduleCategory R =>
      φ.app _ (stdSimplex.obj₀Equiv.symm j))
      (show horn₂₀.ι₀₁ ≫ ι₀ ≫ spanCollapse ≫ z = ι₀ ≫ lift squareMax (snd _ _) ≫ z by
        rw [← ι₀_comp_assoc, ← Category.assoc (horn₂₀.ι₀₁ ▷ _), ι₀₁_spanCollapse])
    refine Eq.mpr (congrArg P (e.trans (congrArg (z.app _) (a₂ := unitSquareVertex j 0)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun i => ?_) rfl)))) (hv j 0 (by simp))
    exact max_eq_left (Fin.zero_le _)
  · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have e := congrArg (fun φ : (Δ[1] : SSet.{u + 1}) ⟶ moduleCategory R =>
      φ.app _ (stdSimplex.obj₀Equiv.symm j))
      (show horn₂₀.ι₀₂ ≫ ι₀ ≫ spanCollapse ≫ z = ι₀ ≫ lift (snd _ _) squareMax ≫ z by
        rw [← ι₀_comp_assoc, ← Category.assoc (horn₂₀.ι₀₂ ▷ _), ι₀₂_spanCollapse])
    refine Eq.mpr (congrArg P (e.trans (congrArg (z.app _) (a₂ := unitSquareVertex 0 j)
      (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))))) (hv 0 j (by simp))
    exact max_eq_left (Fin.zero_le _)

/-- A shift of a module without differential is the corner of a square on it which is both a
pushout and a pullback and has zero objects at the other corners. -/
theorem exists_square_of_shifted (L M : SemifreeModule R.1.obj) (hL : ∀ i, L.differential i = 0)
    (hM : ∀ i, M.differential i = 0) (σ : L.basis ≃ M.basis)
    (hσ : ∀ i, M.degree (σ i) = L.degree i + 1) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R,
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
        SSet.IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
        z.app _ (unitSquareVertex 0 0) = moduleObject R L ∧
        z.app _ (unitSquareVertex 1 1) = moduleObject R M ∧
        ∀ a b : Fin 2, a ≠ b →
          SSet.IsZeroVertex (moduleCategory R) (z.app _ (unitSquareVertex a b)) := by
  have := quasicategory_moduleCategory R
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj)
  have : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  let K := SemifreeModule.cone (𝟙 L.toDGModule)
  have hnull : SemifreeModule.IsNullHomotopy (𝟙 L.toDGModule) (0 : L.toDGModule ⟶ M.toDGModule)
      fun i => (M.gen (σ i)).val := by
    refine ⟨fun i => hσ i ▸ M.gen_mem (σ i), fun i => ?_⟩
    rw [M.d_gen, hM, hL, Finsupp.mapRange_zero, map_zero]
    exact add_zero _
  let q : K.toDGModule ⟶ M.toDGModule :=
    SemifreeModule.coneLift (𝟙 L.toDGModule) 0 _ hnull
  have hq : SemifreeModule.IsCellQuotient (L := L) (K := K) (P := M)
      (SemifreeModule.coneIncl (𝟙 L.toDGModule)) q Sum.inl
      (fun p => (Sum.inr (σ.symm p) : L.basis ⊕ L.basis)) :=
    { injective := Sum.inl_injective
      injective_section := Sum.inr_injective.comp σ.symm.injective
      range_section := by
        ext b
        refine ⟨fun ⟨p, hp⟩ ⟨l, hl⟩ => Sum.inl_ne_inr (hl.trans hp.symm), fun hb => ?_⟩
        rcases b with b | b
        · exact absurd ⟨b, rfl⟩ hb
        · exact ⟨σ b, congrArg Sum.inr (σ.symm_apply_apply b)⟩
      degree := fun _ => rfl
      degree_section := fun p => ((hσ (σ.symm p)).symm.trans
        (congrArg M.degree (σ.apply_symm_apply p)) :)
      map_gen := SemifreeModule.mapBasis_gen (M := L) (M' := K) _ _ _
      proj_incl := fun l => K.lift_gen _ _ _ (Sum.inl l : L.basis ⊕ L.basis)
      proj_gen := fun p => (K.lift_gen _ _ _ (Sum.inr (σ.symm p) : L.basis ⊕ L.basis)).trans
        (congrArg (fun j => (M.gen j).val) (σ.apply_symm_apply p)) }
  let S := quotientSquare (L := (show (semifreeModules R).Obj from L))
    (K := (show (semifreeModules R).Obj from K)) (P := (show (semifreeModules R).Obj from M))
    (Z := (show (semifreeModules R).Obj from Z)) hq
  let z := CoherentNerve.strictSquare S ≫ (moduleNerveIso R).hom
  have hZ : SSet.IsZeroVertex (moduleCategory R) (moduleObject R Z) := by
    rw [← toModuleCategory_vertexOf]
    exact isZeroVertex_app_iso (moduleNerveIso R)
      (isZeroVertex_of_isEmpty (Z := (show (semifreeModules R).Obj from Z)) _ rfl)
  have hKz : SSet.IsZeroVertex (moduleCategory R) (moduleObject R K) := by
    rw [← toModuleCategory_vertexOf]
    refine isZeroVertex_app_iso (moduleNerveIso R) ?_
    obtain ⟨e, he⟩ := CoherentNerve.exists_edge_of_morphism (moduleHom
      (M := (show (semifreeModules R).Obj from K)) (N := (show (semifreeModules R).Obj from Z)) 0)
    have hr := invertsEdge_moduleHom (M := (show (semifreeModules R).Obj from K))
      (N := (show (semifreeModules R).Obj from Z))
      (SemifreeModule.quasiIsomorphisms_cone_id L hL (Z := Z))
    obtain ⟨I⟩ := hr.nonempty_invStruct
    have := isIso_homMk_of_invStruct (I.ofEq (hom' := e) he.symm)
    exact isZeroVertex_of_iso (asIso (Truncated.HomotopyCategory.homMk e.toTruncated)).symm
      (isZeroVertex_of_isEmpty (Z := (show (semifreeModules R).Obj from Z)) _ rfl)
  have hpush := (isPushoutSquare_comp_iso_iff (CoherentNerve.strictSquare S)
    (moduleNerveIso R).hom).2 (isPushoutSquare_quotientSquare hq)
  refine ⟨z, hpush, ?_, moduleSquare_vertex S 0 0, moduleSquare_vertex S 1 1, fun a b hab => ?_⟩
  · have : Quasicategory (SimplicialNerve (semifreeModules R).Obj).op :=
      SSet.JoyalHorn.quasicategory_op
    have : Quasicategory (moduleCategory R).op := SSet.JoyalHorn.quasicategory_op
    rw [isPullbackSquare_iff_opSquare, ← opSquare_comp]
    refine (isPushoutSquare_comp_iso_iff _ _).2 ?_
    rw [← isPullbackSquare_iff_opSquare]
    exact isPullbackSquare_quotientSquare hq
  · rw [moduleSquare_vertex]
    fin_cases a <;> fin_cases b
    exacts [absurd rfl hab, hZ, hKz, absurd rfl hab]

include hcolim in
/-- A property closed under small colimits passes from a module without differential to its
shift. -/
theorem of_shifted (L M : SemifreeModule R.1.obj) (hL : ∀ i, L.differential i = 0)
    (hM : ∀ i, M.differential i = 0) (σ : L.basis ≃ M.basis)
    (hσ : ∀ i, M.degree (σ i) = L.degree i + 1) (h : P (moduleObject R L)) :
    P (moduleObject R M) := by
  obtain ⟨z, hpush, -, h₀, h₁, hzero⟩ := exists_square_of_shifted L M hL hM σ hσ
  refine h₁ ▸ of_isPushoutSquare P hcolim z hpush fun a b hab => ?_
  fin_cases a <;> fin_cases b
  exacts [h₀.symm ▸ h, of_isZeroVertex P hcolim (hzero 0 1 (by decide)),
    of_isZeroVertex P hcolim (hzero 1 0 (by decide)), absurd rfl hab]

include hcolim hfib in
/-- A shift of a module without differential has the property exactly when the module has it. -/
theorem iff_of_shifted (L M : SemifreeModule R.1.obj) (hL : ∀ i, L.differential i = 0)
    (hM : ∀ i, M.differential i = 0) (σ : L.basis ≃ M.basis)
    (hσ : ∀ i, M.degree (σ i) = L.degree i + 1) :
    P (moduleObject R L) ↔ P (moduleObject R M) := by
  refine ⟨of_shifted P hcolim L M hL hM σ hσ, fun h => ?_⟩
  obtain ⟨z, -, hpull, h₀, h₁, hzero⟩ := exists_square_of_shifted L M hL hM σ hσ
  exact h₀ ▸ hfib _ _ _ _ _ _ _ _ _ _ _ (hzero 0 1 (by decide)) hpull
    (of_isZeroVertex P hcolim (hzero 1 0 (by decide))) (h₁.symm ▸ h)

include hcolim hfib in
/-- A property of modules that holds at the unit and is closed under small colimits and fibres
holds at the shifts of the unit. -/
theorem shift_unit_of_closed (h0 : P (unitObject R)) (n : ℤ) :
    P (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)) := by
  let U : ℤ → SemifreeModule R.1.obj := fun n => (SemifreeModule.unit R.1.obj).shift n
  have hd : ∀ n i, (U n).differential i = 0 := fun n i => by
    show (n.negOnePow : ℤ) • (SemifreeModule.unit R.1.obj).suspend n 0 = 0
    rw [map_zero, smul_zero]
  have step : ∀ m, P (moduleObject R (U m)) ↔ P (moduleObject R (U (m + 1))) := fun m =>
    iff_of_shifted P hcolim hfib (U m) (U (m + 1)) (hd m) (hd (m + 1)) (Equiv.refl _)
      fun _ => (zero_add _).trans (congrArg (· + 1) (zero_add m)).symm
  have h1 : P (moduleObject R (U 0)) := (step 0).2
    ((iff_of_shifted P hcolim hfib (SemifreeModule.unit R.1.obj) (U (0 + 1)) (fun _ => rfl)
      (hd _) (Equiv.refl _) fun _ => rfl).1 h0)
  induction n using Int.induction_on with
  | zero => exact h1
  | succ i hi => exact (step i).1 hi
  | pred i hi =>
    refine (step (-i - 1)).2 ?_
    rwa [sub_add_cancel]

variable (R) in
/-- **The unit generates.**  When its shifts are compact, every property of modules that holds at
the unit and is closed under small colimits and fibres holds at every module. -/
theorem forall_of_unitObject_of_closed
    (hcpt : ∀ n : ℤ, SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u}
      (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)))
    (hdet : DetectsInvertible
      (Set.range fun n : ℤ => moduleObject R ((SemifreeModule.unit R.1.obj).shift n)))
    (P : (moduleCategory R) _⦋0⦌ → Prop) (h0 : P (unitObject R))
    (hcolim : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n)) (p : K ⟶ moduleCategory R)
      (c : (coconeSpace p) _⦋0⦌), (∀ v : K _⦋0⦌, P (p.app _ v)) → SSet.IsColimitCocone c →
        P (coconeApex c))
    (hfib : ∀ (a b z y : (moduleCategory R) _⦋0⦌) (f'' : Edge a z) (g : Edge z y) (g'' : Edge a b)
      (f : Edge b y) (h : Edge a y) (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
        SSet.IsZeroVertex (moduleCategory R) z → SSet.IsPullbackSquare τ₁ τ₂ → P b → P y → P a)
    (y : (moduleCategory R) _⦋0⦌) : P y := by
  have := quasicategory_moduleCategory R
  let G₀ := Set.range fun n : ℤ => moduleObject R ((SemifreeModule.unit R.1.obj).shift n)
  have : Small.{u} G₀ := small_range _
  have hC : SSet.IsCocomplete.{u} (moduleCategory R) :=
    fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  have hfill : HasSmallFillers.{u} (moduleCategory R) :=
    hasSmallFillers_of_locallySmall (exists_small_homSpace_moduleCategory R)
  have hcolims : ∀ K : SSet.{u + 1}, (∀ d, Small.{u} (K.obj d)) →
      HasColimitsOfShape K (moduleCategory R) :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hC hK
  obtain ⟨G, hGsmall, hG, hGP, hclosed⟩ := exists_small_colimitClosed Cardinal.isRegular_aleph0
    hfill hcolims {g | SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} g ∧ P g}
    (fun N hN h x hh hk => ⟨hh.isCardinalCompact Cardinal.isRegular_aleph0 hN fun v => (hk v).1,
      of_isColimitCocone P hcolim (fun d => small_obj_of_hasCardinalLT hN d) hh fun v => (hk v).2⟩)
    G₀ (by
      rintro _ ⟨n, rfl⟩
      exact ⟨hcpt n, shift_unit_of_closed P hcolim hfib h0 n⟩)
  obtain ⟨K, hK, h, -, hh, hk⟩ := exists_isColimitCocone_of_detecting Cardinal.isRegular_aleph0
    hfill hcolims G (fun s hs => (hGP hs).1) hclosed
    (fun a b e he => hdet e fun s hs => he s (hG hs)) y
  exact of_isColimitCocone P hcolim hK hh fun v => (hGP (hk v)).2

end DerivedGeometry
