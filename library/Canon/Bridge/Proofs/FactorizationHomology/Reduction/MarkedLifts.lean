/-
Lifts of triangles of families of surfaces to covering morphisms of families of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GlueMaps
import Canon.Lemmas.FactorizationHomology.MarkedLift
import Canon.Lemmas.InfinityCat.OperadicNerveSimplexMap
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedReading

/-!
# Lifts to covering morphisms of marked planes

A first-marked lift of a triangle of families of surfaces is the triangle of the lifted
morphisms and of the one path over the given path.

* `exists_partTriangle_of_lift`, `exists_partTriangle_of_liftUpTo`, `path_lift_unique`: the
  lifts.
* `markedMulBeside`, `markedDotBeside`, `markedEmptyBeside`: two discs multiplied, the first of
  two discs attached and no disc, beside the marked plane; `forgetFam_dotHom` and the others:
  they lie over the morphisms of attachments.
-/

universe u w

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface Mkd2Op

/-- The morphism of families of surfaces under a morphism of families of marked surfaces. -/
abbrev forgetFam : Families.{u} ⥤ SurfaceFamilies.{u} :=
  famFunctor (hC' := Surface.continuous_comp.{u} false) forgetMarksFunctor

theorem coversMarks_of_path {X Y : Families.{u}} {F G : X ⟶ Y} (γ : Path F G)
    (h : CoversMarks G) (t : I) : CoversMarks (γ t) :=
  coveringClass.mem_path (F := γ 1)
    { toFun := fun s => γ (unitInterval.symm (s * unitInterval.symm t))
      continuous_toFun := γ.continuous.comp
        (unitInterval.continuous_symm.comp (continuous_id.mul continuous_const))
      source' := congrArg γ (Subtype.ext (by simp))
      target' := congrArg γ (Subtype.ext (by simp)) }
    (show CoversMarks (γ 1) by rw [γ.target]; exact h)

theorem exists_path_of_obj {A B C : Families.{u}} {f : A ⟶ B} {g : B ⟶ C}
    (hf : CoversMarks f) (hg : CoversMarks g) {h₀ : forgetFam.obj A ⟶ forgetFam.obj C}
    (γ₀ : Path h₀ (forgetFam.map f ≫ forgetFam.map g)) {x : (Mkd2Op.{u}).1 _⦋2⦌}
    (hy : forgetMarks.app _ x = OperadicNerve.triangle (forgetFam.map f) (forgetFam.map g) γ₀)
    (key : ∀ i : Fin 3, (x.1.obj ⟨⟨i⟩⟩ : Families.{u}) = (![A, B, C] : Fin 3 → Families.{u}) i) :
    ∃ (h : A ⟶ C) (γ : Path h (f ≫ g)), CoversMarks h ∧ (∀ t, forgetFam.map (γ t) = γ₀ t) ∧
      x.1 = OperadicNerve.triangle f g γ := by
  obtain ⟨x, hm'⟩ := x
  have e : (OperadicNerve.nerveMap (U' := Surface.forget.{u} false)
      (hC' := Surface.continuous_comp.{u} false) (hC := MarkedPointSurface.continuous_comp.{u})
      forgetMarksFunctor continuous_val).app _ x =
      OperadicNerve.triangle (forgetFam.map f) (forgetFam.map g) γ₀ := hy
  obtain ⟨a, b, c, hc, hxc⟩ : ∃ (a : A ⟶ B) (b : B ⟶ C)
      (c : (SimplicialCategory.sHom A C) _⦋1⦌) (hc : (SimplicialCategory.sHom A C).δ 0 c =
        SimplicialCategory.homEquiv' A C (a ≫ b)), x = CoherentNerve.triangle a b c hc := by
    obtain ⟨h0, h1, h2⟩ : x.obj ⟨⟨0⟩⟩ = A ∧ x.obj ⟨⟨1⟩⟩ = B ∧ x.obj ⟨⟨2⟩⟩ = C :=
      ⟨key 0, key 1, key 2⟩
    subst h0 h1 h2
    exact ⟨_, _, _, _, CoherentNerve.eq_triangle x⟩
  subst hxc
  have ha : forgetFam.map a = forgetFam.map f := by
    refine eq_of_heq (HEq.trans (heq_of_eq ?_) ((congr_arg_heq CoherentNerve.edge₀₁ e).trans
      (heq_of_eq (CoherentNerve.edge₀₁_triangle _ _ _ _))))
    refine Eq.symm ((CoherentNerve.underlying_comp_map _ _ _).trans ?_)
    exact congrArg forgetFam.map (CoherentNerve.edge₀₁_triangle a b c hc)
  have hb : forgetFam.map b = forgetFam.map g := by
    refine eq_of_heq (HEq.trans (heq_of_eq ?_) ((congr_arg_heq CoherentNerve.edge₁₂ e).trans
      (heq_of_eq (CoherentNerve.edge₁₂_triangle _ _ _ _))))
    refine Eq.symm ((CoherentNerve.underlying_comp_map _ _ _).trans ?_)
    exact congrArg forgetFam.map (CoherentNerve.edge₁₂_triangle a b c hc)
  obtain rfl := injective_famFunctor_map _ _ ha
  obtain rfl := injective_famFunctor_map _ _ hb
  have hcc : (TopCat.toSSet.map (TopCat.ofHom (X := A ⟶ C) (Y := forgetFam.obj A ⟶ forgetFam.obj C)
      ⟨forgetFam.map, continuous_famFunctor_map (hC' := Surface.continuous_comp.{u} false)
        forgetMarksFunctor continuous_val A C⟩)).app (op ⦋1⦌) c = Fam.pathEdge γ₀ := by
    refine eq_of_heq (HEq.trans (heq_of_eq ?_) ((congr_arg_heq CoherentNerve.twoCell e).trans
      (heq_of_eq (CoherentNerve.twoCell_triangle _ _ _ _))))
    exact (congrArg _ (CoherentNerve.twoCell_triangle a b c hc)).symm
  have hpt : ∀ t : I, forgetFam.map
      (Fam.simplexMap c (stdSimplexHomeomorphUnitInterval.symm t)) = γ₀ t := fun t =>
    (congrArg (fun z => Fam.simplexMap z (stdSimplexHomeomorphUnitInterval.symm t)) hcc).trans
      (congrArg γ₀ (stdSimplexHomeomorphUnitInterval.apply_symm_apply t))
  let γ : Path (Fam.simplexMap c (stdSimplexHomeomorphUnitInterval.symm 0)) (a ≫ b) :=
    { toFun := fun t => Fam.simplexMap c (stdSimplexHomeomorphUnitInterval.symm t)
      continuous_toFun := (Fam.simplexMap c).continuous.comp
        stdSimplexHomeomorphUnitInterval.symm.continuous
      source' := rfl
      target' := injective_famFunctor_map _ _
        (((hpt 1).trans γ₀.target).trans (forgetFam.map_comp a b).symm) }
  have hcover : ∀ t, CoversMarks (γ t) := coversMarks_of_path γ (coversMarks_comp_of hf hg)
  refine ⟨_, γ, γ.source ▸ hcover 0, hpt, CoherentNerve.triangle_congr rfl rfl
    ?_ hc (Fam.δ_zero_pathEdge γ)⟩
  refine Fam.simplexMap_injective (ContinuousMap.ext fun s => ?_)
  exact (congrArg (Fam.simplexMap c) (stdSimplexHomeomorphUnitInterval.symm_apply_apply s)).symm

/-- The number of members at a vertex of a lift of a triangle of families of surfaces. -/
theorem card_obj_of_forgetMarks {A B C : Families.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {h₀ : forgetFam.obj A ⟶ forgetFam.obj C}
    {γ₀ : Path h₀ (forgetFam.map f ≫ forgetFam.map g)} {x : (Mkd2Op.{u}).1 _⦋2⦌}
    (hy : forgetMarks.app _ x = OperadicNerve.triangle (forgetFam.map f) (forgetFam.map g) γ₀)
    (i : Fin 3) :
    (x.1.obj ⟨⟨i⟩⟩ : Families.{u}).1 = ((![A, B, C] : Fin 3 → Families.{u}) i).1 := by
  have e := congrArg (fun z : (OperadicNerve (Surface.forget.{u} false)
    (Surface.continuous_comp.{u} false)) _⦋2⦌ => (z.obj ⟨⟨i⟩⟩ : SurfaceFamilies.{u}).1) hy
  fin_cases i <;> exact e

theorem exists_path_of_lift {A B C : Families.{u}} (hA : IsFirstMarked A)
    (hB : IsFirstMarked B) (hC : IsFirstMarked C) {f : A ⟶ B} {g : B ⟶ C}
    (hf : CoversMarks f) (hg : CoversMarks g) {h₀ : forgetFam.obj A ⟶ forgetFam.obj C}
    (γ₀ : Path h₀ (forgetFam.map f ≫ forgetFam.map g)) {x : (Mkd2Op.{u}).1 _⦋2⦌}
    (hx : IsFirstMarkedLift x (OperadicNerve.triangle (forgetFam.map f) (forgetFam.map g) γ₀)) :
    ∃ (h : A ⟶ C) (γ : Path h (f ≫ g)), CoversMarks h ∧ (∀ t, forgetFam.map (γ t) = γ₀ t) ∧
      x.1 = OperadicNerve.triangle f g γ := by
  refine exists_path_of_obj hf hg γ₀ hx.1 fun i => ?_
  have m := hx.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)
  change ∀ a : Fin (x.1.obj ⟨⟨i⟩⟩).1, (x.1.obj ⟨⟨i⟩⟩).2 a = _ at m
  have e := card_obj_of_forgetMarks hx.1 i
  fin_cases i
  exacts [IsFirstMarked.eq m hA e, IsFirstMarked.eq m hB e, IsFirstMarked.eq m hC e]

theorem eq_of_marked_rule {A B : Families.{u}} {c : ℕ → Prop} [DecidablePred c]
    (hA : ∀ i : Fin A.1, A.2 i = if c i.val then markedPlane else plane)
    (hB : ∀ i : Fin B.1, B.2 i = if c i.val then markedPlane else plane) (h : A.1 = B.1) :
    A = B := by
  obtain ⟨n, A⟩ := A
  obtain ⟨n', B⟩ := B
  obtain rfl : n = n' := h
  obtain rfl : A = B := funext fun a => (hA a).trans (hB a).symm
  rfl

/-- A lift of a triangle with the first plane marked before a vertex is the triangle of lifted
morphisms. -/
theorem exists_path_of_liftUpTo {A B C : Families.{u}} {n : ℕ}
    (hA : ∀ i : Fin A.1, A.2 i = if i.val = 0 ∧ 0 < n then markedPlane else plane)
    (hB : ∀ i : Fin B.1, B.2 i = if i.val = 0 ∧ 1 < n then markedPlane else plane)
    (hC : ∀ i : Fin C.1, C.2 i = if i.val = 0 ∧ 2 < n then markedPlane else plane)
    {f : A ⟶ B} {g : B ⟶ C}
    (hf : CoversMarks f) (hg : CoversMarks g) {h₀ : forgetFam.obj A ⟶ forgetFam.obj C}
    (γ₀ : Path h₀ (forgetFam.map f ≫ forgetFam.map g)) {x : (Mkd2Op.{u}).1 _⦋2⦌}
    (hx : IsFirstMarkedLiftUpTo n x
      (OperadicNerve.triangle (forgetFam.map f) (forgetFam.map g) γ₀)) :
    ∃ (h : A ⟶ C) (γ : Path h (f ≫ g)), CoversMarks h ∧ (∀ t, forgetFam.map (γ t) = γ₀ t) ∧
      x.1 = OperadicNerve.triangle f g γ := by
  refine exists_path_of_obj hf hg γ₀ hx.1 fun i => ?_
  have m := hx.2.1 (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)
  change ∀ a : Fin (x.1.obj ⟨⟨i⟩⟩).1, (x.1.obj ⟨⟨i⟩⟩).2 a =
    if a.val = 0 ∧ i.val < n then markedPlane else plane at m
  have e := card_obj_of_forgetMarks hx.1 i
  fin_cases i
  exacts [eq_of_marked_rule (c := fun v => v = 0 ∧ 0 < n) m hA e,
    eq_of_marked_rule (c := fun v => v = 0 ∧ 1 < n) m hB e,
    eq_of_marked_rule (c := fun v => v = 0 ∧ 2 < n) m hC e]

/-- A lift of a triangle with the first plane marked before a vertex is, among covering
morphisms, the triangle of the lifted morphisms. -/
theorem exists_partTriangle_of_liftUpTo {A B C : coveringClass.{w + 1}.Wide} {n : ℕ}
    (hA : ∀ i : Fin A.fam.1, A.fam.2 i = if i.val = 0 ∧ 0 < n then markedPlane else plane)
    (hB : ∀ i : Fin B.fam.1, B.fam.2 i = if i.val = 0 ∧ 1 < n then markedPlane else plane)
    (hC : ∀ i : Fin C.fam.1, C.fam.2 i = if i.val = 0 ∧ 2 < n then markedPlane else plane)
    {X Y Z : SurfaceFamilies.{w + 1}} (eA : forgetFam.obj A.fam = X)
    (eB : forgetFam.obj B.fam = Y) (eC : forgetFam.obj C.fam = Z) {f₀ : X ⟶ Y} {g₀ : Y ⟶ Z}
    {h₀ : X ⟶ Z} {γ₀ : Path h₀ (f₀ ≫ g₀)} {f : A ⟶ B} {g : B ⟶ C}
    (hf : forgetFam.map f.1 ≍ f₀) (hg : forgetFam.map g.1 ≍ g₀)
    {x : (Mkd2Op.{w + 1}).1 _⦋2⦌}
    (hx : IsFirstMarkedLiftUpTo n x (OperadicNerve.triangle f₀ g₀ γ₀)) :
    ∃ (h : A ⟶ C) (γ : Path h (f ≫ g)), (∀ t, forgetFam.map (γ t).1 ≍ γ₀ t) ∧
      x = (partTriangle (P := coveringPart.{w}) (X := ⟨A, trivial⟩) (Y := ⟨B, trivial⟩)
        (Z := ⟨C, trivial⟩) f g γ).simplex := by
  subst eA eB eC
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain ⟨h, γ, hh, hγ, hxe⟩ := exists_path_of_liftUpTo hA hB hC f.2 g.2 γ₀ hx
  have hc := coversMarks_of_path γ (coversMarks_comp_of f.2 g.2)
  refine ⟨⟨h, hh⟩, ⟨⟨fun t => ⟨γ t, hc t⟩, continuous_induced_rng.2 γ.continuous⟩,
    Subtype.ext γ.source, Subtype.ext γ.target⟩, fun t => heq_of_eq (hγ t), Subtype.ext ?_⟩
  exact hxe.trans (OperadicNerve.triangle_congr rfl rfl fun _ => rfl)

/-- A lift of a triangle of families of surfaces is the triangle of lifted morphisms. -/
theorem exists_partTriangle_of_lift {A B C : coveringClass.{w + 1}.Wide}
    (hA : IsFirstMarked A.fam) (hB : IsFirstMarked B.fam) (hC : IsFirstMarked C.fam)
    {X Y Z : SurfaceFamilies.{w + 1}} (eA : forgetFam.obj A.fam = X)
    (eB : forgetFam.obj B.fam = Y) (eC : forgetFam.obj C.fam = Z) {f₀ : X ⟶ Y} {g₀ : Y ⟶ Z}
    {h₀ : X ⟶ Z} {γ₀ : Path h₀ (f₀ ≫ g₀)} {f : A ⟶ B} {g : B ⟶ C}
    (hf : forgetFam.map f.1 ≍ f₀) (hg : forgetFam.map g.1 ≍ g₀)
    {x : (Mkd2Op.{w + 1}).1 _⦋2⦌}
    (hx : IsFirstMarkedLift x (OperadicNerve.triangle f₀ g₀ γ₀)) :
    ∃ (h : A ⟶ C) (γ : Path h (f ≫ g)), (∀ t, forgetFam.map (γ t).1 ≍ γ₀ t) ∧
      x = (partTriangle (P := coveringPart.{w}) (X := ⟨A, trivial⟩) (Y := ⟨B, trivial⟩)
        (Z := ⟨C, trivial⟩) f g γ).simplex := by
  subst eA eB eC
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain ⟨h, γ, hh, hγ, hxe⟩ := exists_path_of_lift hA hB hC f.2 g.2 γ₀ hx
  have hc := coversMarks_of_path γ (coversMarks_comp_of f.2 g.2)
  refine ⟨⟨h, hh⟩, ⟨⟨fun t => ⟨γ t, hc t⟩, continuous_induced_rng.2 γ.continuous⟩,
    Subtype.ext γ.source, Subtype.ext γ.target⟩, fun t => heq_of_eq (hγ t), Subtype.ext ?_⟩
  exact hxe.trans (OperadicNerve.triangle_congr rfl rfl fun _ => rfl)

/-- Two lifts of a path are equal. -/
theorem path_lift_unique {A C : coveringClass.{w + 1}.Wide} {h h' e : A ⟶ C} (γ : Path h e)
    (γ' : Path h' e) {X Z : SurfaceFamilies.{w + 1}} {γ₀ : I → (X ⟶ Z)}
    (hγ : ∀ t, forgetFam.map (γ t).1 ≍ γ₀ t) (hγ' : ∀ t, forgetFam.map (γ' t).1 ≍ γ₀ t) (t : I) :
    γ t = γ' t :=
  FamClass.wide_ext (injective_famFunctor_map _ _ (eq_of_heq ((hγ t).trans (hγ' t).symm)))

theorem heq_forgetFam_map {m n : ℕ} {P : Fin m → MarkedPointSurface.{u}}
    {Q : Fin n → MarkedPointSurface.{u}} {P' : Fin m → Surface.{u} false}
    {Q' : Fin n → Surface.{u} false} (hP : ∀ i, (P i).surface = P' i)
    (hQ : ∀ j, (Q j).surface = Q' j) (τ : Fin m → Fin n) (c : ∀ i, P i ⟶ Q (τ i))
    (c' : ∀ i, P' i ⟶ Q' (τ i)) (h : ∀ i, (c i).1 ≍ c' i)
    (F : @Quiver.Hom Families.{u} _ ⟨m, P⟩ ⟨n, Q⟩)
    (hF : ∀ i, F.1 i = Sum.inr ⟨τ i, c i⟩) (F' : @Quiver.Hom SurfaceFamilies.{u} _ ⟨m, P'⟩ ⟨n, Q'⟩)
    (hF' : ∀ i, F'.1 i = Sum.inr ⟨τ i, c' i⟩) : forgetFam.map F ≍ F' := by
  obtain rfl : (fun i => (P i).surface) = P' := funext hP
  obtain rfl : (fun j => (Q j).surface) = Q' := funext hQ
  obtain rfl : (fun i => (c i).1) = c' := funext fun i => eq_of_heq (h i)
  refine heq_of_eq (Subtype.ext (funext fun i => ?_))
  refine Eq.trans ?_ (hF' i).symm
  exact congrArg (mapComponent (hC := MarkedPointSurface.continuous_comp.{u})
    (hC' := Surface.continuous_comp.{u} false) (U' := Surface.forget.{u} false)
    forgetMarksFunctor) (hF i)

/-! ### The morphisms of the marked plane and planes -/

theorem isFirstMarked_one : IsFirstMarked (markedOne markedPlane.{u}).fam := fun i => by
  fin_cases i; rfl

theorem isFirstMarked_pair : IsFirstMarked (markedPair markedPlane.{u} plane).fam := fun i => by
  fin_cases i <;> rfl

theorem isFirstMarked_triple : IsFirstMarked (markedTriple markedPlane.{u} plane plane).fam :=
  fun i => by fin_cases i <;> rfl

theorem forgetFam_obj_one :
    forgetFam.obj (markedOne markedPlane.{u}).fam = Mfld2Op.single (Surface.plane false) :=
  rfl

theorem forgetFam_obj_pair :
    forgetFam.obj (markedPair markedPlane.{u} plane).fam = Mfld2Op.withDisk (Surface.plane false) :=
  congrArg (Sigma.mk 2) (funext fun i => by fin_cases i <;> rfl)

theorem forgetFam_obj_triple :
    forgetFam.obj (markedTriple markedPlane.{u} plane plane).fam =
      Mfld2Op.withTwoDisks (Surface.plane false) :=
  congrArg (Sigma.mk 3) (funext fun i => by fin_cases i <;> rfl)

theorem disjoint_unmarked_planeProd {a b : IncreasingMap} (h : ∀ x y, a x ≠ b y) :
    Disjoint (Set.range (MarkedPointSurface.forget.map
        (unmarkedFunctor.map (Surface.planeProd.{u} a IncreasingMap.id))))
      (Set.range (MarkedPointSurface.forget.map
        (unmarkedFunctor.map (Surface.planeProd.{u} b IncreasingMap.id)))) :=
  Surface.disjoint_range_planeProd_of_fst h

/-- Two discs multiplied beside the marked plane. -/
def markedMulBeside : markedTriple markedPlane.{u} plane plane ⟶ markedPair markedPlane plane :=
  joinLast (𝟙 _) (unmarkedFunctor.map (Surface.planeProd IncreasingMap.negExp IncreasingMap.id))
    (unmarkedFunctor.map (Surface.planeProd IncreasingMap.exp IncreasingMap.id))
    (disjoint_unmarked_planeProd fun x y =>
      ((IncreasingMap.negExp_neg x).trans (IncreasingMap.exp_pos y)).ne)
    (hits_id _) fun _ hq => absurd hq (Finset.notMem_empty _)

/-- The first of two discs attached to the marked plane. -/
def markedDotBeside : markedTriple markedPlane.{u} plane plane ⟶ markedPair markedPlane plane :=
  joinFirst (markedEnd (Surface.planeProd IncreasingMap.squeeze IncreasingMap.id)
      (toContinuousMap_planeProd_zero (IncreasingMap.squeeze_of_nonpos le_rfl) rfl))
    (discIn attachSector) (𝟙 _) (disjoint_markedEnd_discIn _ inSeparated_attachSector)
    (fun _ hq => Or.inl ⟨ModelDisk.ofPlane 0,
      (toContinuousMap_planeProd_zero (IncreasingMap.squeeze_of_nonpos le_rfl) rfl).trans
        (Finset.mem_singleton.1 hq).symm⟩) (hits_id _)

/-- No disc beside the marked plane. -/
def markedEmptyBeside : markedOne markedPlane.{u} ⟶ markedPair markedPlane plane :=
  ⟨Fam.Hom.ofIndexed (X := (markedOne markedPlane).fam) (Y := (markedPair markedPlane plane).fam)
      (fun _ => (0 : Fin 2)) (fun _ => 𝟙 markedPlane) (fun _ => injective_markedForget_map _)
      fun _ _ h => absurd h Mfld2Op.fin_one_not_lt,
    fun j q hq => by
      fin_cases j
      exacts [⟨(0 : Fin 1), 𝟙 _, rfl, hits_id _ q hq⟩, absurd hq (Finset.notMem_empty _)]⟩

theorem forgetFam_dotHom : forgetFam.map dotHom.{u}.1 ≍
    Mfld2Op.attachHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id := by
  refine heq_forgetFam_map (fun i => by fin_cases i <;> rfl) (fun _ => rfl) _ _ _
    (fun i => ?_) _
    (fun _ => rfl) _ fun _ => rfl
  fin_cases i
  exacts [heq_of_eq dotHom_eq.1, heq_of_eq dotHom_eq.2]

theorem forgetFam_markedMulBeside : forgetFam.map markedMulBeside.{u}.1 ≍
    Mfld2Op.attachMulHom (Surface.plane.{u} false) := by
  refine heq_forgetFam_map (fun i => by fin_cases i <;> rfl)
    (fun j => by fin_cases j <;> rfl) _ _ _ (fun i => ?_) _
    (fun _ => rfl) _ fun _ => rfl
  fin_cases i <;> exact HEq.rfl

theorem forgetFam_markedDotBeside : forgetFam.map markedDotBeside.{u}.1 ≍
    Mfld2Op.attachLeftHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id := by
  refine heq_forgetFam_map (fun i => by fin_cases i <;> rfl)
    (fun j => by fin_cases j <;> rfl) _ _ _ (fun i => ?_) _
    (fun _ => rfl) _ fun _ => rfl
  fin_cases i
  exacts [heq_of_eq dotHom_eq.1, heq_of_eq dotHom_eq.2, HEq.rfl]

theorem forgetFam_markedEmptyBeside : forgetFam.map markedEmptyBeside.{u}.1 ≍
    Mfld2Op.besideDiskHom (Surface.plane.{u} false) := by
  refine heq_forgetFam_map (fun _ => rfl)
    (fun j => by fin_cases j <;> rfl) _ _ _ (fun i => ?_) _
    (fun _ => rfl) _ fun _ => rfl
  fin_cases i
  exact HEq.rfl

/-- The morphisms of marked families over composites. -/
theorem heq_forgetFam_comp {A B C : coveringClass.{u}.Wide} {f : A ⟶ B} {g : B ⟶ C}
    {X Y Z : SurfaceFamilies.{u}} (eA : forgetFam.obj A.fam = X)
    (eB : forgetFam.obj B.fam = Y) (eC : forgetFam.obj C.fam = Z) {f₀ : X ⟶ Y} {g₀ : Y ⟶ Z}
    (hf : forgetFam.map f.1 ≍ f₀) (hg : forgetFam.map g.1 ≍ g₀) :
    forgetFam.map (f ≫ g).1 ≍ f₀ ≫ g₀ := by
  subst eA eB eC
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact heq_of_eq (forgetFam.map_comp f.1 g.1)

theorem heq_forgetFam_id {A : coveringClass.{u}.Wide} {X : SurfaceFamilies.{u}}
    (eA : forgetFam.obj A.fam = X) : forgetFam.map (𝟙 A : A ⟶ A).1 ≍ 𝟙 X := by
  subst eA
  exact heq_of_eq (forgetFam.map_id A.fam)

end FactorizationHomology.Bridge

end
