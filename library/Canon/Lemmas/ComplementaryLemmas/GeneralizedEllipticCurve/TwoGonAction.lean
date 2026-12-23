import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.TwoGon

/-!
# The action of the smooth points on two lines that meet in two points
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  MvPolynomial

open scoped MonObj

noncomputable section

namespace ComplementaryLemmas.TwoGon

/-- The equation `t t' = 1`. -/
def torusEquations : Set (MvPolynomial (Fin 2) ℤ) := {X 0 * X 1 - 1}

variable (K : Type u) [CommRing K]

/-- The multiplicative group as the scheme of solutions of `t t' = 1`. -/
abbrev torus : Over (Spec (.of K)) := solutions K torusEquations

variable {K} {T T' : Over (Spec (.of K))}

/-- The unit of a point of the multiplicative group. -/
def unitOf (f : T ⟶ torus K) : Γ(T.left, ⊤)ˣ :=
  .mkOfMulEqOne (solutions.coord f 0) (solutions.coord f 1) (by
    have h := solutions.aeval_coord f (p := X 0 * X 1 - 1) rfl
    simpa [sub_eq_zero] using h)

/-- The point of the multiplicative group with a given unit. -/
def unitPoint (t : Γ(T.left, ⊤)ˣ) : T ⟶ torus K :=
  solutions.mk ![t, ↑t⁻¹] (by
    rintro _ rfl
    simp)

theorem unitOf_unitPoint (t : Γ(T.left, ⊤)ˣ) : unitOf (unitPoint (K := K) t) = t :=
  Units.ext (solutions.coord_mk _ _ 0)

theorem unitPoint_unitOf (f : T ⟶ torus K) : unitPoint (unitOf f) = f :=
  solutions.hom_ext fun i => by
    fin_cases i
    exacts [solutions.coord_mk _ _ 0, solutions.coord_mk _ _ 1]

theorem unitOf_comp (f : T' ⟶ T) (g : T ⟶ torus K) :
    unitOf (f ≫ g) = Units.map f.left.appTop.hom (unitOf g) :=
  Units.ext (solutions.coord_comp f g 0)

/-- A unit on one of the two components. -/
def onComponent {A : Type u} [CommRing A] (b : Bool) (t : Aˣ) : UnitIdempotent A :=
  ⟨t, bif b then 1 else 0, by cases b <;> simp⟩

theorem onComponent_mul {A : Type u} [CommRing A] (a b : Bool) (t s : Aˣ) :
    onComponent a t * onComponent b s = onComponent (a ^^ b) (t * s) := by
  refine UnitIdempotent.ext rfl ?_
  rw [UnitIdempotent.idem_mul]
  cases a <;> cases b <;> simp [onComponent]
  ring

theorem map_onComponent {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (b : Bool)
    (t : Aˣ) : UnitIdempotent.map f (onComponent b t) = onComponent b (Units.map f t) :=
  UnitIdempotent.ext rfl (by cases b; exacts [map_zero f, map_one f])

variable (K) in
/-- The two components of the scheme of units and idempotents. -/
def component (b : Bool) : torus K ⟶ UnitIdempotent.scheme K :=
  (UnitIdempotent.pointsEquiv _).symm (onComponent b (unitOf (𝟙 _)))

theorem pointsEquiv_comp_component (f : T ⟶ torus K) (b : Bool) :
    UnitIdempotent.pointsEquiv T (f ≫ component K b) = onComponent b (unitOf f) := by
  rw [UnitIdempotent.pointsEquiv_comp, component, MulEquiv.apply_symm_apply, map_onComponent,
    ← unitOf_comp, Category.comp_id]

variable (K) in
/-- The function that is invertible on one of the two components only. -/
def indicator (b : Bool) : Γ((UnitIdempotent.scheme K).left, ⊤) :=
  bif b then (UnitIdempotent.pointsEquiv _ (𝟙 _)).idem
    else 1 - (UnitIdempotent.pointsEquiv _ (𝟙 _)).idem

theorem appTop_indicator (f : T ⟶ UnitIdempotent.scheme K) (b : Bool) :
    f.left.appTop (indicator K b) = bif b then (UnitIdempotent.pointsEquiv _ f).idem
      else 1 - (UnitIdempotent.pointsEquiv _ f).idem := by
  have h := congrArg UnitIdempotent.idem (UnitIdempotent.pointsEquiv_comp f (𝟙 _))
  rw [Category.comp_id] at h
  cases b
  · rw [indicator, cond_false, cond_false, map_sub, map_one, h]
    rfl
  · exact h.symm

theorem onComponent_unit_eq {A : Type u} [CommRing A] (x : UnitIdempotent A) (b : Bool)
    (h : IsUnit (bif b then x.idem else 1 - x.idem)) : onComponent b x.unit = x := by
  refine UnitIdempotent.ext rfl ?_
  cases b
  · refine (IsUnit.mul_left_cancel (show IsUnit (1 - x.idem) from h) ?_ : (0 : A) = x.idem)
    linear_combination x.isIdem
  · refine (IsUnit.mul_left_cancel (show IsUnit x.idem from h) ?_ : (1 : A) = x.idem)
    linear_combination -x.isIdem

variable (K) in
theorem isOpenImmersion_component_and_range (b : Bool) : IsOpenImmersion (component K b).left ∧
    Set.range (component K b).left = (UnitIdempotent.scheme K).left.basicOpen (indicator K b) := by
  refine isOpenImmersion_of_isUnit (component K b) (indicator K b) ?_ fun T f hf => ?_
  · have h := pointsEquiv_comp_component (𝟙 (torus K)) b
    rw [Category.id_comp] at h
    rw [appTop_indicator, h]
    cases b <;> simp [onComponent]
  · rw [appTop_indicator] at hf
    have h := onComponent_unit_eq _ b hf
    refine ⟨unitPoint (UnitIdempotent.pointsEquiv T f).unit, ?_, fun g hg => ?_⟩
    · refine (UnitIdempotent.pointsEquiv T).injective ?_
      rw [pointsEquiv_comp_component, unitOf_unitPoint, h]
    · change g ≫ component K b = f at hg
      rw [← hg, pointsEquiv_comp_component]
      exact (unitPoint_unitOf g).symm

variable (K) in
/-- The two components cover the scheme of units and idempotents. -/
theorem isOverCover_component : IsOverCover (component K) where
  isOpenImmersion b := (isOpenImmersion_component_and_range K b).1
  exists_eq x := by
    have h : x ∈ (UnitIdempotent.scheme K).left.basicOpen (indicator K true) ∨
        x ∈ (UnitIdempotent.scheme K).left.basicOpen (indicator K false) := by
      rw [Scheme.mem_basicOpen_top, Scheme.mem_basicOpen_top]
      refine IsLocalRing.isUnit_or_isUnit_of_isUnit_add ?_
      rw [← map_add]
      convert isUnit_one
      rw [← map_one ((UnitIdempotent.scheme K).left.presheaf.germ ⊤ x trivial).hom]
      congr 1
      exact add_sub_cancel _ _
    rcases h with h | h
    · exact ⟨true, (isOpenImmersion_component_and_range K true).2.ge h⟩
    · exact ⟨false, (isOpenImmersion_component_and_range K false).2.ge h⟩

variable {m : ℕ}

/-- A unit `t` moves the point `(a, b)` of the node to `(t a, t⁻¹ b)`. -/
def scale (t : Γ(T.left, ⊤)ˣ) (f : T ⟶ node K m) : T ⟶ node K m :=
  nodePoint (t * solutions.coord f 0) (↑t⁻¹ * solutions.coord f 1)
    (by
      rw [mul_pow]
      linear_combination (t : Γ(T.left, ⊤)) ^ (m + 1) * ↑t⁻¹ * pow_mul_coord f)
    (by
      rw [mul_pow]
      linear_combination (t : Γ(T.left, ⊤)) * ↑t⁻¹ ^ (m + 1) * mul_pow_coord f)

theorem coord_scale_zero (t : Γ(T.left, ⊤)ˣ) (f : T ⟶ node K m) :
    solutions.coord (scale t f) 0 = t * solutions.coord f 0 :=
  solutions.coord_mk _ _ 0

theorem coord_scale_one (t : Γ(T.left, ⊤)ˣ) (f : T ⟶ node K m) :
    solutions.coord (scale t f) 1 = ↑t⁻¹ * solutions.coord f 1 :=
  solutions.coord_mk _ _ 1

theorem one_scale (f : T ⟶ node K m) : scale 1 f = f :=
  node_ext (by rw [coord_scale_zero, Units.val_one, one_mul])
    (by rw [coord_scale_one, inv_one, Units.val_one, one_mul])

theorem mul_scale (s t : Γ(T.left, ⊤)ˣ) (f : T ⟶ node K m) :
    scale (s * t) f = scale s (scale t f) :=
  node_ext (by simp only [coord_scale_zero, Units.val_mul, mul_assoc])
    (by simp only [coord_scale_one, mul_inv, Units.val_mul, mul_assoc])

theorem comp_scale (g : T' ⟶ T) (t : Γ(T.left, ⊤)ˣ) (f : T ⟶ node K m) :
    g ≫ scale t f = scale (Units.map g.left.appTop.hom t) (g ≫ f) :=
  node_ext (by
      rw [solutions.coord_comp, coord_scale_zero, coord_scale_zero, map_mul, solutions.coord_comp]
      rfl)
    (by
      rw [solutions.coord_comp, coord_scale_one, coord_scale_one, map_mul, solutions.coord_comp]
      rfl)

theorem scale_toNode (t : Γ(T.left, ⊤)ˣ) (x : UnitIdempotent Γ(T.left, ⊤)) :
    scale t (toNode (K := K) m x) = toNode m (onComponent false t * x) := by
  have h : (onComponent false t * x).idem = x.idem := by
    rw [UnitIdempotent.idem_mul]
    simp [onComponent]
  refine node_ext ?_ ?_
  · rw [coord_scale_zero, coord_toNode_zero, coord_toNode_zero, h, UnitIdempotent.unit_mul,
      Units.val_mul, mul_assoc]
    rfl
  · rw [coord_scale_one, coord_toNode_one, coord_toNode_one, h, UnitIdempotent.unit_mul, mul_inv,
      Units.val_mul, mul_assoc]
    rfl

/-- A scheme over `K` where `0 = 1` has one morphism to every scheme over `K`. -/
theorem subsingleton_hom_of_zero_eq_one (h : (0 : Γ(T.left, ⊤)) = 1) (X : Over (Spec (.of K))) :
    Subsingleton (T ⟶ X) := by
  have : IsEmpty T.left := ⟨fun x => by
    have h' := congrArg (T.left.presheaf.germ ⊤ x trivial) h
    rw [map_zero, map_one] at h'
    exact zero_ne_one h'⟩
  exact ⟨fun f g => Over.OverMorphism.ext ((isInitialOfIsEmpty (X := T.left)).hom_ext _ _)⟩

variable (K m) in
/-- A component of the group acts on a chart of the curve. -/
def actComponent (p : Bool × Bool) : torus K ⊗ node K m ⟶ curve K m :=
  scale (unitOf (fst _ _)) (snd _ _) ≫ chart K m (p.1 ^^ p.2)

theorem comp_actComponent (g : T ⟶ torus K ⊗ node K m) (p : Bool × Bool) :
    g ≫ actComponent K m p =
      scale (unitOf (g ≫ fst _ _)) (g ≫ snd _ _) ≫ chart K m (p.1 ^^ p.2) := by
  rw [actComponent, ← Category.assoc, comp_scale, unitOf_comp]

theorem comp_actComponent_eq (p q : Bool × Bool) (T : Over (Spec (.of K)))
    (g h : T ⟶ torus K ⊗ node K m)
    (w : g ≫ (component K p.1 ⊗ₘ chart K m p.2) = h ≫ (component K q.1 ⊗ₘ chart K m q.2)) :
    g ≫ actComponent K m p = h ≫ actComponent K m q := by
  obtain ⟨a, i⟩ := p
  obtain ⟨b, k⟩ := q
  have w₁ : (g ≫ fst _ _) ≫ component K a = (h ≫ fst _ _) ≫ component K b := by
    simpa using congrArg (· ≫ fst _ _) w
  have w₂ : (g ≫ snd _ _) ≫ chart K m i = (h ≫ snd _ _) ≫ chart K m k := by
    simpa using congrArg (· ≫ snd _ _) w
  have w₃ := congrArg (UnitIdempotent.pointsEquiv T) w₁
  rw [pointsEquiv_comp_component, pointsEquiv_comp_component] at w₃
  have ht : unitOf (g ≫ fst _ _) = unitOf (h ≫ fst _ _) := congrArg UnitIdempotent.unit w₃
  have hab : a = b ∨ (0 : Γ(T.left, ⊤)) = 1 := by
    have := congrArg UnitIdempotent.idem w₃
    cases a <;> cases b
    exacts [Or.inl rfl, Or.inr this, Or.inr this.symm, Or.inl rfl]
  rcases hab with rfl | hab
  · rw [comp_actComponent, comp_actComponent, ht]
    rcases Bool.eq_or_eq_not k i with rfl | rfl
    · rw [(cancel_mono (chart K m k)).1 w₂]
    · obtain ⟨x, hx, hx'⟩ := exists_of_comp_chart_eq w₂
      rw [← hx, ← hx', scale_toNode, scale_toNode, toNode_comp_chart, mul_assoc]
      congr 2
      cases a <;> cases i <;> rfl
  · have := subsingleton_hom_of_zero_eq_one hab (curve K m)
    exact Subsingleton.elim _ _

variable (K m) in
/-- The action of the group on the curve. -/
def act : UnitIdempotent.scheme K ⊗ curve K m ⟶ curve K m :=
  ((isOverCover_component K).tensorHom (isOverCover_chart K m)).desc (actComponent K m)
    comp_actComponent_eq

/-- The action on points of the components and charts. -/
theorem lift_comp_act (a i : Bool) (g : T ⟶ torus K) (f : T ⟶ node K m) :
    lift (g ≫ component K a) (f ≫ chart K m i) ≫ act K m =
      scale (unitOf g) f ≫ chart K m (a ^^ i) := by
  have h := ((isOverCover_component K).tensorHom (isOverCover_chart K m)).ι_desc
    (actComponent K m) comp_actComponent_eq (a, i)
  have h' := congrArg (lift g f ≫ ·) h
  simp only [comp_actComponent, lift_fst, lift_snd, lift_map_assoc] at h'
  exact h'

variable (K m) in
/-- The group scheme of units and idempotents acts on the curve. -/
instance : ModObj (UnitIdempotent.scheme K) (curve K m) :=
  modObjOfCover (isOverCover_component K) (isOverCover_chart K m) (act K m)
    (fun i => by
      have h : (1 : node K m ⟶ UnitIdempotent.scheme K) = unitPoint 1 ≫ component K false := by
        refine (UnitIdempotent.pointsEquiv _).injective ?_
        rw [map_one, pointsEquiv_comp_component, unitOf_unitPoint]
        rfl
      have h' := lift_comp_act false i (unitPoint 1) (𝟙 (node K m))
      rw [Category.id_comp] at h'
      rw [h, h', unitOf_unitPoint, one_scale, Category.id_comp, Bool.false_xor])
    (fun a b i T g h x => by
      have e : g ≫ component K a * h ≫ component K b =
          unitPoint (unitOf g * unitOf h) ≫ component K (a ^^ b) := by
        refine (UnitIdempotent.pointsEquiv _).injective ?_
        rw [map_mul, pointsEquiv_comp_component, pointsEquiv_comp_component,
          pointsEquiv_comp_component, unitOf_unitPoint, onComponent_mul]
      rw [e, lift_comp_act, lift_comp_act, lift_comp_act, unitOf_unitPoint, mul_scale,
        Bool.xor_assoc])

variable (K m) in
/-- The group as the complement of the singular points of the curve. -/
def incl : UnitIdempotent.scheme K ⟶ curve K m :=
  inclusion K m ≫ chart K m false

instance : IsOpenImmersion (incl K m).left :=
  inferInstanceAs (IsOpenImmersion ((inclusion K m).left ≫ (chart K m false).left))

theorem comp_incl (g : T ⟶ UnitIdempotent.scheme K) :
    g ≫ incl K m = toNode m (UnitIdempotent.pointsEquiv T g) ≫ chart K m false := by
  rw [incl, ← Category.assoc, comp_inclusion]

variable (K m) in
/-- The action extends the multiplication of the group. -/
theorem whiskerLeft_incl_comp_act :
    UnitIdempotent.scheme K ◁ incl K m ≫ act K m = μ ≫ incl K m := by
  refine ((isOverCover_component K).tensorHom (isOverCover_component K)).hom_ext fun p => ?_
  obtain ⟨a, b⟩ := p
  have h₁ : (component K a ⊗ₘ component K b) ≫ UnitIdempotent.scheme K ◁ incl K m =
      lift (fst _ _ ≫ component K a) (toNode m (onComponent b (unitOf (snd _ _))) ≫
        chart K m false) := by
    rw [← pointsEquiv_comp_component, ← comp_incl]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
    · simp
  have h₂ : (component K a ⊗ₘ component K b) ≫ μ =
      (fst _ _ ≫ component K a) * (snd _ _ ≫ component K b) := by
    rw [Hom.mul_def]
    rfl
  rw [← Category.assoc, h₁, lift_comp_act, ← Category.assoc, h₂, comp_incl, map_mul,
    pointsEquiv_comp_component, pointsEquiv_comp_component, scale_toNode]
  cases a
  · rfl
  · rw [toNode_comp_chart]
    congr 2
    refine (mul_right_comm _ _ _).trans (congrArg (· * _) ?_)
    exact (onComponent_mul false true _ 1).trans (congrArg (onComponent true) (mul_one _))

end ComplementaryLemmas.TwoGon
