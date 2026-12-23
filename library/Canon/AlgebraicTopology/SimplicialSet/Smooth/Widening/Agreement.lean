import Canon.AlgebraicTopology.SimplicialSet.Smooth

open CategoryTheory Limits Opposite Simplicial

noncomputable section

universe u v

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C] {I : Type v} {U : I → C} {V : C}

/-- Points of a wide pullback of presheaves are determined by their components. -/
theorem widePullback_obj_ext {J : Type} {B : Cᵒᵖ ⥤ Type v} {F : J → Cᵒᵖ ⥤ Type v}
    {g : ∀ j, F j ⟶ B} [HasWidePullback B F g] {X : C} {x y : (widePullback B F g).obj (op X)}
    (hπ : ∀ j, (WidePullback.π g j).app _ x = (WidePullback.π g j).app _ y)
    (hb : (WidePullback.base g).app _ x = (WidePullback.base g).app _ y) : x = y := by
  apply yonedaEquiv.symm.injective
  apply WidePullback.hom_ext
  · intro j
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hπ]
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hb]

/-- Two points of a coproduct of presheaves, taken through the coprojections, agree only when
their indices and their points agree. -/
theorem sigma_ι_app_eq {J : Type v} (G : J → Cᵒᵖ ⥤ Type v) (W : Cᵒᵖ) {j j' : J}
    {y : (G j).obj W} {y' : (G j').obj W}
    (h : (Sigma.ι G j).app W y = (Sigma.ι G j').app W y') :
    (⟨j, y⟩ : Σ j, (G j).obj W) = ⟨j', y'⟩ := by
  let hc := isColimitOfPreserves ((evaluation Cᵒᵖ (Type v)).obj W)
    (colimit.isColimit (Discrete.functor G))
  let s : Cocone (Discrete.functor G ⋙ (evaluation Cᵒᵖ (Type v)).obj W) :=
    { pt := Σ j, (G j).obj W
      ι := Discrete.natTrans fun j => ↾fun y => ⟨j.as, y⟩ }
  have e : ∀ (j : J) (y : (G j).obj W), hc.desc s ((Sigma.ι G j).app W y) = ⟨j, y⟩ :=
    fun j y => ConcreteCategory.congr_hom (hc.fac s ⟨j⟩) y
  rw [← e, ← e, h]

/-- Every point of a coproduct of presheaves comes from one of its summands. -/
theorem sigma_ι_app_surjective {J : Type v} (G : J → Cᵒᵖ ⥤ Type v) (W : Cᵒᵖ)
    (x : (∐ G).obj W) : ∃ j y, (Sigma.ι G j).app W y = x := by
  let hc := isColimitOfPreserves ((evaluation Cᵒᵖ (Type v)).obj W)
    (colimit.isColimit (Discrete.functor G))
  obtain ⟨⟨j⟩, y, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
  exact ⟨j, y, rfl⟩

/-- The presheaf fibre product `Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})` of representables. -/
abbrev cechSummand (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I) : Cᵒᵖ ⥤ Type v :=
  widePullback (yoneda.obj V) (fun k => yoneda.obj (U (α k))) fun k => yoneda.map (f (α k))

/-- The point of `cechSummand f α` over `X` with components `g k : X ⟶ U (α k)` over `b`. -/
def cechSummandMk (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I) {X : C} (b : X ⟶ V)
    (g : ∀ k, X ⟶ U (α k)) (h : ∀ k, g k ≫ f (α k) = b) : (cechSummand f α).obj (op X) :=
  yonedaEquiv (WidePullback.lift (yoneda.map b) (fun k => yoneda.map (g k))
    fun k => by rw [← Functor.map_comp, h])

/-- The components of `cechSummandMk`. -/
@[simp]
theorem cechSummandMk_π (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I) {X : C} (b : X ⟶ V)
    (g : ∀ k, X ⟶ U (α k)) (h : ∀ k, g k ≫ f (α k) = b) (k : Fin (m + 1)) :
    (WidePullback.π (fun k => yoneda.map (f (α k))) k).app (op X) (cechSummandMk f α b g h) =
      g k := by
  rw [cechSummandMk, ← yonedaEquiv_comp, WidePullback.lift_π, yonedaEquiv_yoneda_map]

/-- The base of `cechSummandMk`. -/
@[simp]
theorem cechSummandMk_base (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I) {X : C}
    (b : X ⟶ V) (g : ∀ k, X ⟶ U (α k)) (h : ∀ k, g k ≫ f (α k) = b) :
    (WidePullback.base (fun k => yoneda.map (f (α k)))).app (op X)
      (cechSummandMk f α b g h) = b := by
  rw [cechSummandMk, ← yonedaEquiv_comp, WidePullback.lift_base, yonedaEquiv_yoneda_map]

/-- The components of a point of `cechSummand f α` lie over its base. -/
theorem cechSummand_π_comp (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I) {X : C}
    (x : (cechSummand f α).obj (op X)) (k : Fin (m + 1)) :
    (WidePullback.π (fun k => yoneda.map (f (α k))) k).app (op X) x ≫ f (α k) =
      (WidePullback.base (fun k => yoneda.map (f (α k)))).app (op X) x :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (WidePullback.π_arrow (fun k => yoneda.map (f (α k))) k) (op X)) x

/-- `cechSummand f α` is empty over `X` exactly when no maps `g k : X ⟶ U (α k)` agree over `V`.
-/
theorem cechSummand_isEmpty_iff (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I) (X : C) :
    IsEmpty ((cechSummand f α).obj (op X)) ↔
      ∀ (b : X ⟶ V) (g : ∀ k, X ⟶ U (α k)), ¬ ∀ k, g k ≫ f (α k) = b := by
  constructor
  · intro hE b g h
    exact hE.false (cechSummandMk f α b g h)
  · intro h
    exact ⟨fun x => h _ _ (cechSummand_π_comp f α x)⟩

/-- When no object maps compatibly to all `U (α k)`, the summand `cechSummand f α` is the initial
presheaf. -/
def cechSummandIsInitial (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I)
    (h : ∀ (X : C) (b : X ⟶ V) (g : ∀ k, X ⟶ U (α k)), ¬ ∀ k, g k ≫ f (α k) = b) :
    IsInitial (cechSummand f α) :=
  haveI : ∀ W : Cᵒᵖ, IsEmpty ((cechSummand f α).obj W) :=
    fun W => (cechSummand_isEmpty_iff f α W.unop).2 (h W.unop)
  IsInitial.ofUniqueHom
    (fun G => { app := fun W => ↾fun x => isEmptyElim x
                naturality := fun _ _ _ => by ext x; exact isEmptyElim x })
    (fun G φ => by ext W x; exact isEmptyElim x)

/-- The family of summands in degree `a`, indexed by `α : [a] → I`. -/
abbrev cechSummands (f : ∀ i, U i ⟶ V) (a : SimplexCategory) :
    (Fin (a.len + 1) → I) → Cᵒᵖ ⥤ Type v :=
  fun α => cechSummand f α

/-- The map from `∐_α Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})` into degree `m` of the Čech nerve:
on the summand `α`, the `k`-th component is followed by the coprojection of index `α k`. -/
def cechNerveComparison (f : ∀ i, U i ⟶ V) (a : SimplexCategory) :
    ∐ cechSummands f a ⟶
      (cechNerveArrow f).cechNerve.obj (op a) :=
  Sigma.desc fun α => WidePullback.lift (WidePullback.base _)
    (fun k => WidePullback.π _ k ≫ Sigma.ι (fun i => yoneda.obj (U i)) (α k))
    fun k => by simp [cechNerveArrow]

/-- On the summand `α`, the `k`-th component of the comparison map is the `k`-th component
followed by the coprojection of index `α k`. -/
@[reassoc (attr := simp)]
theorem ι_cechNerveComparison_π (f : ∀ i, U i ⟶ V) (a : SimplexCategory)
    (α : Fin (a.len + 1) → I) (k : Fin (a.len + 1)) :
    Sigma.ι (cechSummands f a) α ≫ cechNerveComparison f a ≫
        WidePullback.π (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom) k =
      WidePullback.π (fun k => yoneda.map (f (α k))) k ≫
        Sigma.ι (fun i => yoneda.obj (U i)) (α k) := by
  rw [cechNerveComparison, Sigma.ι_desc_assoc]
  exact WidePullback.lift_π (arrows := fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom)
    _ _ _ k

/-- On the summand `α`, the comparison map keeps the base. -/
@[reassoc (attr := simp)]
theorem ι_cechNerveComparison_base (f : ∀ i, U i ⟶ V) (a : SimplexCategory)
    (α : Fin (a.len + 1) → I) :
    Sigma.ι (cechSummands f a) α ≫ cechNerveComparison f a ≫
        WidePullback.base (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom) =
      WidePullback.base (fun k => yoneda.map (f (α k))) := by
  rw [cechNerveComparison, Sigma.ι_desc_assoc]
  exact WidePullback.lift_base (arrows := fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom)
    _ _ _

/-- The comparison map on points: the `k`-th component. -/
theorem cechNerveComparison_app_π (f : ∀ i, U i ⟶ V) (a : SimplexCategory)
    (α : Fin (a.len + 1) → I) (k : Fin (a.len + 1)) {X : C} (x : (cechSummand f α).obj (op X)) :
    (WidePullback.π (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom) k).app (op X)
        ((cechNerveComparison f a).app (op X) ((Sigma.ι (cechSummands f a) α).app (op X) x)) =
      (Sigma.ι (fun i => yoneda.obj (U i)) (α k)).app (op X)
        ((WidePullback.π (fun k => yoneda.map (f (α k))) k).app (op X) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (ι_cechNerveComparison_π f a α k) (op X)) x

/-- The comparison map on points: the base. -/
theorem cechNerveComparison_app_base (f : ∀ i, U i ⟶ V) (a : SimplexCategory)
    (α : Fin (a.len + 1) → I) {X : C} (x : (cechSummand f α).obj (op X)) :
    (WidePullback.base (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom)).app (op X)
        ((cechNerveComparison f a).app (op X) ((Sigma.ι (cechSummands f a) α).app (op X) x)) =
      (WidePullback.base (fun k => yoneda.map (f (α k)))).app (op X) x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (ι_cechNerveComparison_base f a α) (op X)) x

/-- A coprojection followed by `∐ᵢ Y(Uᵢ) → Y(V)`, on points. -/
theorem cechNerveArrow_hom_ι_app (f : ∀ i, U i ⟶ V) (i : I) {X : C} (g : X ⟶ U i) :
    (cechNerveArrow f).hom.app (op X) ((Sigma.ι (fun i => yoneda.obj (U i)) i).app (op X) g) =
      g ≫ f i :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (Sigma.ι_desc (fun i => yoneda.map (f i)) i) (op X)) g

/-- Degree `a` of the Čech nerve is the coproduct over `α : [a] → I` of the presheaf fibre
products `Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α a})`: pointwise, coproducts of presheaves of sets
are disjoint and stable under fibre products. -/
instance isIso_cechNerveComparison (f : ∀ i, U i ⟶ V) (a : SimplexCategory) :
    IsIso (cechNerveComparison f a) := by
  suffices h : ∀ W, IsIso ((cechNerveComparison f a).app W) from NatIso.isIso_of_isIso_app _
  intro W
  obtain ⟨X⟩ := W
  rw [isIso_iff_bijective]
  constructor
  · intro x y hxy
    obtain ⟨α, x, rfl⟩ := sigma_ι_app_surjective _ _ x
    obtain ⟨β, y, rfl⟩ := sigma_ι_app_surjective _ _ y
    have hk : ∀ k, (⟨α k, (WidePullback.π (fun k => yoneda.map (f (α k))) k).app (op X) x⟩ :
        Σ i, (yoneda.obj (U i)).obj (op X)) =
          ⟨β k, (WidePullback.π (fun k => yoneda.map (f (β k))) k).app (op X) y⟩ := by
      intro k
      refine sigma_ι_app_eq (fun i => yoneda.obj (U i)) (op X) ?_
      rw [← cechNerveComparison_app_π, ← cechNerveComparison_app_π, hxy]
    have hαβ : α = β := funext fun k => congrArg Sigma.fst (hk k)
    subst hαβ
    have hb := congrArg
      ((WidePullback.base (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom)).app (op X)) hxy
    rw [cechNerveComparison_app_base, cechNerveComparison_app_base] at hb
    have hxy' : x = y :=
      widePullback_obj_ext (fun k => eq_of_heq (Sigma.mk.inj_iff.mp (hk k)).2) hb
    rw [hxy']
  · intro x
    have hs : ∀ k, ∃ i g, (Sigma.ι (fun i => yoneda.obj (U i)) i).app (op X) g =
        (WidePullback.π (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom) k).app (op X) x :=
      fun k => sigma_ι_app_surjective _ _ _
    choose α g hg using hs
    obtain ⟨b, hb⟩ : ∃ b : X ⟶ V, b =
        (WidePullback.base (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom)).app (op X) x :=
      ⟨_, rfl⟩
    have hc : ∀ k, g k ≫ f (α k) = b := by
      intro k
      rw [← cechNerveArrow_hom_ι_app, hg k, hb]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (WidePullback.π_arrow (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom) k) (op X)) x
    refine ⟨(Sigma.ι (cechSummands f a) α).app (op X) (cechSummandMk f α b g hc), ?_⟩
    refine widePullback_obj_ext (fun k => ?_) ?_
    · rw [cechNerveComparison_app_π, cechSummandMk_π, hg k]
    · rw [cechNerveComparison_app_base, cechSummandMk_base, hb]

/-- The map of summands along `θ : [n] → [m]`, from the summand `α` to the summand `α ∘ θ`: its
`k`-th component is the `θ k`-th projection. -/
def cechSummandMap (f : ∀ i, U i ⟶ V) {m n : ℕ} (θ : Fin (n + 1) → Fin (m + 1))
    (α : Fin (m + 1) → I) : cechSummand f α ⟶ cechSummand f (fun k => α (θ k)) :=
  WidePullback.lift (WidePullback.base _) (fun k => WidePullback.π _ (θ k))
    fun k => WidePullback.π_arrow (fun k => yoneda.map (f (α k))) (θ k)

/-- The components of `cechSummandMap`. -/
@[reassoc (attr := simp)]
theorem cechSummandMap_π (f : ∀ i, U i ⟶ V) {m n : ℕ} (θ : Fin (n + 1) → Fin (m + 1))
    (α : Fin (m + 1) → I) (k : Fin (n + 1)) :
    cechSummandMap f θ α ≫ WidePullback.π (fun k => yoneda.map (f (α (θ k)))) k =
      WidePullback.π (fun k => yoneda.map (f (α k))) (θ k) :=
  WidePullback.lift_π (arrows := fun k => yoneda.map (f (α (θ k)))) _ _ _ k

/-- The base of `cechSummandMap`. -/
@[reassoc (attr := simp)]
theorem cechSummandMap_base (f : ∀ i, U i ⟶ V) {m n : ℕ} (θ : Fin (n + 1) → Fin (m + 1))
    (α : Fin (m + 1) → I) :
    cechSummandMap f θ α ≫ WidePullback.base (fun k => yoneda.map (f (α (θ k)))) =
      WidePullback.base (fun k => yoneda.map (f (α k))) :=
  WidePullback.lift_base (arrows := fun k => yoneda.map (f (α (θ k)))) _ _ _

/-- The simplicial operator of `∐_α Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})` along `θ : a ⟶ b`:
the summand `α` goes to the summand `α ∘ θ` by `cechSummandMap`. -/
def fibreProductFormMap (f : ∀ i, U i ⟶ V) {a b : SimplexCategory} (θ : a ⟶ b) :
    ∐ cechSummands f b ⟶ ∐ cechSummands f a :=
  Sigma.desc fun α => cechSummandMap f θ.toOrderHom α ≫
    Sigma.ι (cechSummands f a) (fun k => α (θ.toOrderHom k))

/-- The `k`-th component of the Čech nerve's simplicial operator along `θ` is the `θ k`-th
component. -/
@[reassoc (attr := simp)]
theorem cechNerve_map_π (f : ∀ i, U i ⟶ V) {a b : SimplexCategory} (θ : a ⟶ b)
    (k : Fin (a.len + 1)) :
    (cechNerveArrow f).cechNerve.map θ.op ≫
        WidePullback.π (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom) k =
      WidePullback.π (fun _ : Fin (b.len + 1) => (cechNerveArrow f).hom) (θ.toOrderHom k) :=
  WidePullback.lift_π (arrows := fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom) _ _ _ k

/-- The Čech nerve's simplicial operators keep the base. -/
@[reassoc (attr := simp)]
theorem cechNerve_map_base (f : ∀ i, U i ⟶ V) {a b : SimplexCategory} (θ : a ⟶ b) :
    (cechNerveArrow f).cechNerve.map θ.op ≫
        WidePullback.base (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom) =
      WidePullback.base (fun _ : Fin (b.len + 1) => (cechNerveArrow f).hom) :=
  WidePullback.lift_base (arrows := fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom) _ _ _

/-- The comparison maps commute with the simplicial operators. -/
@[reassoc]
theorem cechNerveComparison_naturality (f : ∀ i, U i ⟶ V) {a b : SimplexCategory} (θ : a ⟶ b) :
    cechNerveComparison f b ≫ (cechNerveArrow f).cechNerve.map θ.op =
      fibreProductFormMap f θ ≫ cechNerveComparison f a := by
  refine Sigma.hom_ext _ _ fun α => WidePullback.hom_ext _ _ _ (fun k => ?_) ?_
  · simp only [Category.assoc, cechNerve_map_π, ι_cechNerveComparison_π, fibreProductFormMap,
      Sigma.ι_desc_assoc]
    exact (cechSummandMap_π_assoc f _ α k _).symm
  · simp only [Category.assoc, cechNerve_map_base, ι_cechNerveComparison_base,
      fibreProductFormMap, Sigma.ι_desc_assoc]
    exact (cechSummandMap_base f _ α).symm

/-- The Čech nerve in the form `∐_{α : [m] → I} Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})`, with
presheaf fibre products, as a simplicial object in presheaves. -/
def cechNerveFibreProductForm (f : ∀ i, U i ⟶ V) : SimplicialObject (Cᵒᵖ ⥤ Type v) where
  obj a := ∐ cechSummands f a.unop
  map θ := fibreProductFormMap f θ.unop
  map_id a := by
    rw [← cancel_mono (cechNerveComparison f a.unop), ← cechNerveComparison_naturality]
    simp only [Quiver.Hom.op_unop, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp]
  map_comp θ φ := by
    rw [← cancel_mono (cechNerveComparison f _), Category.assoc,
      ← cechNerveComparison_naturality, ← cechNerveComparison_naturality,
      ← cechNerveComparison_naturality_assoc]
    simp only [Quiver.Hom.op_unop, CategoryTheory.Functor.map_comp]

/-- The simplicial isomorphism between the fibre product form and the Čech nerve of
`∐ᵢ Y(Uᵢ) → Y(V)`. -/
def cechNerveFibreProductFormIso (f : ∀ i, U i ⟶ V) :
    cechNerveFibreProductForm f ≅ (cechNerveArrow f).cechNerve :=
  NatIso.ofComponents
    (fun a => (asIso (cechNerveComparison f a.unop) :
      ∐ cechSummands f a.unop ≅ (cechNerveArrow f).cechNerve.obj (op a.unop)))
    fun θ => (cechNerveComparison_naturality f θ.unop).symm

/-- `Presheaf.cechNerve f` is, as a simplicial presheaf, isomorphic to the fibre product form:
in degree `m` and at every object, `∐_{α : [m] → I} Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})`. -/
def cechNerveIsoFibreProductForm (f : ∀ i, U i ⟶ V) :
    cechNerve f ≅ ((cechNerveFibreProductForm f).flip : Cᵒᵖ ⥤ SSet.{v}) :=
  (flipFunctor _ _ _).mapIso (cechNerveFibreProductFormIso f).symm

/-- The `k`-th face map of the fibre product form deletes the `k`-th index. -/
theorem fibreProductFormMap_δ (f : ∀ i, U i ⟶ V) {n : ℕ} (k : Fin (n + 2)) :
    fibreProductFormMap f (SimplexCategory.δ (n := n) k) =
      Sigma.desc fun α : Fin (n + 2) → I => cechSummandMap f k.succAbove α ≫
        Sigma.ι (cechSummands f ⦋n⦌) (fun j => α (k.succAbove j)) :=
  rfl

/-- The `k`-th degeneracy map of the fibre product form duplicates the `k`-th index. -/
theorem fibreProductFormMap_σ (f : ∀ i, U i ⟶ V) {n : ℕ} (k : Fin (n + 1)) :
    fibreProductFormMap f (SimplexCategory.σ (n := n) k) =
      Sigma.desc fun α : Fin (n + 1) → I => cechSummandMap f k.predAbove α ≫
        Sigma.ι (cechSummands f ⦋n + 1⦌) (fun j => α (k.predAbove j)) :=
  rfl

/-- Under the comparison, the augmentation is, on the summand `α`, the base
`Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m}) → Y(V)`. -/
@[reassoc (attr := simp)]
theorem ι_cechNerveComparison_augmentation (f : ∀ i, U i ⟶ V) (a : SimplexCategory)
    (α : Fin (a.len + 1) → I) :
    Sigma.ι (cechSummands f a) α ≫ cechNerveComparison f a ≫
        (cechNerveArrow f).augmentedCechNerve.hom.app (op a) =
      WidePullback.base (fun k => yoneda.map (f (α k))) :=
  ι_cechNerveComparison_base f a α

/-- Under the comparison, the augmentation in degree `a` is the map out of
`∐_α Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})` that is the base on each summand. -/
theorem cechNerveComparison_base (f : ∀ i, U i ⟶ V) (a : SimplexCategory) :
    cechNerveComparison f a ≫
        WidePullback.base (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom) =
      Sigma.desc fun α : Fin (a.len + 1) → I =>
        WidePullback.base (fun k => yoneda.map (f (α k))) :=
  Sigma.hom_ext _ _ fun α =>
    (ι_cechNerveComparison_base f a α).trans (Sigma.ι_desc (fun α : Fin (a.len + 1) → I =>
      WidePullback.base (fun k => yoneda.map (f (α k)))) α).symm

/-- The augmentation of the fibre product form: on the summand `α`, the base
`Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m}) → Y(V)`. -/
def fibreProductFormAugmentation (f : ∀ i, U i ⟶ V) :
    cechNerveFibreProductForm f ⟶ (SimplicialObject.const _).obj (yoneda.obj V) where
  app a := Sigma.desc fun α : Fin (a.unop.len + 1) → I =>
    WidePullback.base (fun k => yoneda.map (f (α k)))
  naturality a b θ := Sigma.hom_ext _ _ fun α => by
    simp only [cechNerveFibreProductForm, fibreProductFormMap, Sigma.ι_desc_assoc,
      Category.assoc, Sigma.ι_desc, Functor.const_obj_map]
    exact cechSummandMap_base f _ α

/-- The components of `Presheaf.cechNerveAugmentation f`: at `W` in degree `a`, the base of the
wide pullback. -/
theorem cechNerveAugmentation_app_app (f : ∀ i, U i ⟶ V) (W : Cᵒᵖ) (a : SimplexCategoryᵒᵖ) :
    ((cechNerveAugmentation f).app W).app a =
      (WidePullback.base (fun _ : Fin (a.unop.len + 1) => (cechNerveArrow f).hom)).app W :=
  rfl

/-- `Presheaf.cechNerveAugmentation f` is the flip of the augmentation of the fibre product form,
carried along `cechNerveFibreProductFormIso`. -/
theorem cechNerveAugmentation_eq_fibreProductForm (f : ∀ i, U i ⟶ V) :
    cechNerveAugmentation f = (flipFunctor _ _ _).map
      ((cechNerveFibreProductFormIso f).inv ≫ fibreProductFormAugmentation f) := by
  apply NatTrans.ext
  funext W
  apply NatTrans.ext
  funext a
  have key : inv (cechNerveComparison f a.unop) ≫
      (Sigma.desc fun α : Fin (a.unop.len + 1) → I =>
        WidePullback.base (fun k => yoneda.map (f (α k)))) =
      WidePullback.base (fun _ : Fin (a.unop.len + 1) => (cechNerveArrow f).hom) :=
    (congrArg (inv (cechNerveComparison f a.unop) ≫ ·)
      (cechNerveComparison_base f a.unop).symm).trans (IsIso.inv_hom_id_assoc _ _)
  exact (NatTrans.congr_app key W).symm

/-- The map `Y(U_{α 0} ×_V ⋯ ×_V U_{α m}) → Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})`. -/
def yonedaCoverIntersectionHom (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I)
    [HasWidePullback V (fun k => U (α k)) fun k => f (α k)] :
    yoneda.obj (coverIntersection f α) ⟶ cechSummand f α :=
  WidePullback.lift (yoneda.map (WidePullback.base fun k => f (α k)))
    (fun k => yoneda.map (WidePullback.π (fun k => f (α k)) k))
    fun k => by rw [← Functor.map_comp, WidePullback.π_arrow]

/-- The components of `yonedaCoverIntersectionHom`. -/
@[reassoc (attr := simp)]
theorem yonedaCoverIntersectionHom_π (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I)
    [HasWidePullback V (fun k => U (α k)) fun k => f (α k)] (k : Fin (m + 1)) :
    yonedaCoverIntersectionHom f α ≫ WidePullback.π (fun k => yoneda.map (f (α k))) k =
      yoneda.map (WidePullback.π (fun k => f (α k)) k) :=
  WidePullback.lift_π (arrows := fun k => yoneda.map (f (α k))) _ _ _ k

/-- The base of `yonedaCoverIntersectionHom`. -/
@[reassoc (attr := simp)]
theorem yonedaCoverIntersectionHom_base (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I)
    [HasWidePullback V (fun k => U (α k)) fun k => f (α k)] :
    yonedaCoverIntersectionHom f α ≫ WidePullback.base (fun k => yoneda.map (f (α k))) =
      yoneda.map (WidePullback.base fun k => f (α k)) :=
  WidePullback.lift_base (arrows := fun k => yoneda.map (f (α k))) _ _ _

/-- Yoneda preserves the wide pullback: `yonedaCoverIntersectionHom` is an isomorphism. -/
instance isIso_yonedaCoverIntersectionHom (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I)
    [HasWidePullback V (fun k => U (α k)) fun k => f (α k)] :
    IsIso (yonedaCoverIntersectionHom f α) := by
  suffices h : ∀ W, IsIso ((yonedaCoverIntersectionHom f α).app W) from
    NatIso.isIso_of_isIso_app _
  rintro ⟨X⟩
  have hπ : ∀ (g : X ⟶ coverIntersection f α) (k : Fin (m + 1)),
      (WidePullback.π (fun k => yoneda.map (f (α k))) k).app (op X)
        ((yonedaCoverIntersectionHom f α).app (op X) g) = g ≫ WidePullback.π _ k :=
    fun g k => ConcreteCategory.congr_hom
      (NatTrans.congr_app (yonedaCoverIntersectionHom_π f α k) (op X)) g
  have hb : ∀ g : X ⟶ coverIntersection f α,
      (WidePullback.base (fun k => yoneda.map (f (α k)))).app (op X)
        ((yonedaCoverIntersectionHom f α).app (op X) g) = g ≫ WidePullback.base _ :=
    fun g => ConcreteCategory.congr_hom
      (NatTrans.congr_app (yonedaCoverIntersectionHom_base f α) (op X)) g
  rw [isIso_iff_bijective]
  constructor
  · intro g g' h
    refine WidePullback.hom_ext _ _ _ (fun k => ?_) ?_
    · rw [← hπ, ← hπ, h]
    · rw [← hb, ← hb, h]
  · intro y
    refine ⟨WidePullback.lift ((WidePullback.base (fun k => yoneda.map (f (α k)))).app (op X) y)
      (fun k => (WidePullback.π (fun k => yoneda.map (f (α k))) k).app (op X) y)
      (cechSummand_π_comp f α y), ?_⟩
    refine widePullback_obj_ext (fun k => ?_) ?_
    · rw [hπ, WidePullback.lift_π]
    · rw [hb, WidePullback.lift_base]

/-- `Y(U_{α 0} ×_V ⋯ ×_V U_{α m}) ≅ Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})`. -/
def yonedaCoverIntersectionIso (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I)
    [HasWidePullback V (fun k => U (α k)) fun k => f (α k)] :
    yoneda.obj (coverIntersection f α) ≅ cechSummand f α :=
  asIso (yonedaCoverIntersectionHom f α)

/-- The map of fibre products along `θ : [n] → [m]`, from `U_α` to `U_{α ∘ θ}`: its `k`-th
component is the `θ k`-th projection. -/
def coverIntersectionMap (f : ∀ i, U i ⟶ V) {m n : ℕ} (θ : Fin (n + 1) → Fin (m + 1))
    (α : Fin (m + 1) → I) [HasWidePullback V (fun k => U (α k)) fun k => f (α k)]
    [HasWidePullback V (fun k => U (α (θ k))) fun k => f (α (θ k))] :
    coverIntersection f α ⟶ coverIntersection f (fun k => α (θ k)) :=
  WidePullback.lift (WidePullback.base _) (fun k => WidePullback.π _ (θ k))
    fun k => WidePullback.π_arrow (fun k => f (α k)) (θ k)

/-- The components of `coverIntersectionMap`. -/
@[reassoc (attr := simp)]
theorem coverIntersectionMap_π (f : ∀ i, U i ⟶ V) {m n : ℕ} (θ : Fin (n + 1) → Fin (m + 1))
    (α : Fin (m + 1) → I) [HasWidePullback V (fun k => U (α k)) fun k => f (α k)]
    [HasWidePullback V (fun k => U (α (θ k))) fun k => f (α (θ k))] (k : Fin (n + 1)) :
    coverIntersectionMap f θ α ≫ WidePullback.π (fun k => f (α (θ k))) k =
      WidePullback.π (fun k => f (α k)) (θ k) :=
  WidePullback.lift_π (arrows := fun k => f (α (θ k))) _ _ _ k

/-- The base of `coverIntersectionMap`. -/
@[reassoc (attr := simp)]
theorem coverIntersectionMap_base (f : ∀ i, U i ⟶ V) {m n : ℕ} (θ : Fin (n + 1) → Fin (m + 1))
    (α : Fin (m + 1) → I) [HasWidePullback V (fun k => U (α k)) fun k => f (α k)]
    [HasWidePullback V (fun k => U (α (θ k))) fun k => f (α (θ k))] :
    coverIntersectionMap f θ α ≫ WidePullback.base (fun k => f (α (θ k))) =
      WidePullback.base (fun k => f (α k)) :=
  WidePullback.lift_base (arrows := fun k => f (α (θ k))) _ _ _

/-- `yonedaCoverIntersectionHom` commutes with the maps along `θ`. -/
@[reassoc]
theorem yonedaCoverIntersectionHom_cechSummandMap (f : ∀ i, U i ⟶ V) {m n : ℕ}
    (θ : Fin (n + 1) → Fin (m + 1)) (α : Fin (m + 1) → I)
    [HasWidePullback V (fun k => U (α k)) fun k => f (α k)]
    [HasWidePullback V (fun k => U (α (θ k))) fun k => f (α (θ k))] :
    yonedaCoverIntersectionHom f α ≫ cechSummandMap f θ α =
      yoneda.map (coverIntersectionMap f θ α) ≫
        yonedaCoverIntersectionHom f (fun k => α (θ k)) := by
  refine WidePullback.hom_ext _ _ _ (fun k => ?_) ?_
  · rw [Category.assoc, cechSummandMap_π, yonedaCoverIntersectionHom_π, Category.assoc,
      yonedaCoverIntersectionHom_π, ← Functor.map_comp, coverIntersectionMap_π]
  · rw [Category.assoc, cechSummandMap_base, yonedaCoverIntersectionHom_base, Category.assoc,
      yonedaCoverIntersectionHom_base, ← Functor.map_comp, coverIntersectionMap_base]

end CategoryTheory.Presheaf

namespace ComplementaryLemmas

open CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C] {I : Type v} {U : I → C} {V : C}

/-- The tuples `α : [a] → I` of members of a family `f i : U i ⟶ V` that meet,
`U_{α 0} ∩ ⋯ ∩ U_{α a} ≠ ∅`: some object maps compatibly to all the `U (α k)`, that is, the presheaf
fibre product `Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α a})` is not empty. -/
abbrev MeetingTuple (f : ∀ i, U i ⟶ V) (a : SimplexCategory) : Type v :=
  {α : Fin (a.len + 1) → I // ∃ X : C, Nonempty ((cechSummand f α).obj (op X))}

/-- If the members of a tuple meet, so do those that `θ : a ⟶ b` picks. -/
abbrev MeetingTuple.comp {f : ∀ i, U i ⟶ V} {a b : SimplexCategory} (α : MeetingTuple f b)
    (θ : a ⟶ b) : MeetingTuple f a :=
  ⟨fun k => α.1 (θ.toOrderHom k), α.2.imp fun X ⟨x⟩ =>
    ⟨(cechSummandMap f θ.toOrderHom α.1).app (op X) x⟩⟩

end ComplementaryLemmas

namespace CategoryTheory.Presheaf

open ComplementaryLemmas

section Printed

variable {C : Type u} [Category.{v} C] {I : Type v} {U : I → C} {V : C} (f : ∀ i, U i ⟶ V)
  [∀ (a : SimplexCategory) (α : MeetingTuple f a),
    HasWidePullback V (fun k => U (α.1 k)) fun k => f (α.1 k)]

/-- The family of printed summands `Y(U_{α 0} ×_V ⋯ ×_V U_{α m})` in degree `a`, for the tuples `α`
that meet. -/
abbrev printedSummands (a : SimplexCategory) : MeetingTuple f a → Cᵒᵖ ⥤ Type v :=
  fun α => yoneda.obj (coverIntersection f α.1)

/-- The members that `θ` picks from a tuple that meets have a fibre product. -/
instance hasWidePullback_comp {a b : SimplexCategory} (α : MeetingTuple f b) (θ : a ⟶ b) :
    HasWidePullback V (fun k => U (α.1 (θ.toOrderHom k))) fun k => f (α.1 (θ.toOrderHom k)) :=
  inferInstanceAs
    (HasWidePullback V (fun k => U ((α.comp θ).1 k)) fun k => f ((α.comp θ).1 k))

/-- The simplicial operator of the printed form along `θ : a ⟶ b`: the summand `α` goes to the
summand `α ∘ θ` by `Y` of `coverIntersectionMap`. -/
def printedMap {a b : SimplexCategory} (θ : a ⟶ b) :
    ∐ printedSummands f b ⟶ ∐ printedSummands f a :=
  Sigma.desc fun α => yoneda.map (coverIntersectionMap f θ.toOrderHom α.1) ≫
    Sigma.ι (printedSummands f a) (α.comp θ)

/-- The `k`-th face map of the printed form deletes the `k`-th index. -/
theorem printedMap_δ {n : ℕ} (k : Fin (n + 2)) :
    haveI (α : MeetingTuple f ⦋n + 1⦌) : HasWidePullback V (fun j => U (α.1 (k.succAbove j)))
        fun j => f (α.1 (k.succAbove j)) := hasWidePullback_comp f α (SimplexCategory.δ k)
    printedMap f (SimplexCategory.δ (n := n) k) =
      Sigma.desc fun α : MeetingTuple f ⦋n + 1⦌ =>
        yoneda.map (coverIntersectionMap f k.succAbove α.1) ≫
          Sigma.ι (printedSummands f ⦋n⦌) (α.comp (SimplexCategory.δ k)) :=
  rfl

/-- The `k`-th degeneracy map of the printed form duplicates the `k`-th index. -/
theorem printedMap_σ {n : ℕ} (k : Fin (n + 1)) :
    haveI (α : MeetingTuple f ⦋n⦌) : HasWidePullback V (fun j => U (α.1 (k.predAbove j)))
        fun j => f (α.1 (k.predAbove j)) := hasWidePullback_comp f α (SimplexCategory.σ k)
    printedMap f (SimplexCategory.σ (n := n) k) =
      Sigma.desc fun α : MeetingTuple f ⦋n⦌ =>
        yoneda.map (coverIntersectionMap f k.predAbove α.1) ≫
          Sigma.ι (printedSummands f ⦋n + 1⦌) (α.comp (SimplexCategory.σ k)) :=
  rfl

/-- The map from the printed summands, those of the tuples that meet, to the presheaf fibre products
of all tuples. -/
def printedInclusion (a : SimplexCategory) : ∐ printedSummands f a ⟶ ∐ cechSummands f a :=
  Sigma.desc fun α => yonedaCoverIntersectionHom f α.1 ≫ Sigma.ι (cechSummands f a) α.1

/-- The map `printedInclusion` on points. -/
theorem printedInclusion_app_ι (a : SimplexCategory) (α : MeetingTuple f a) (W : Cᵒᵖ)
    (x : (printedSummands f a α).obj W) :
    (printedInclusion f a).app W ((Sigma.ι (printedSummands f a) α).app W x) =
      (Sigma.ι (cechSummands f a) α.1).app W ((yonedaCoverIntersectionHom f α.1).app W x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Sigma.ι_desc
    (fun α : MeetingTuple f a =>
      yonedaCoverIntersectionHom f α.1 ≫ Sigma.ι (cechSummands f a) α.1) α) W) x

/-- The tuples that do not meet contribute nothing: `printedInclusion` is an isomorphism. -/
instance isIso_printedInclusion (a : SimplexCategory) : IsIso (printedInclusion f a) := by
  suffices h : ∀ W, IsIso ((printedInclusion f a).app W) from NatIso.isIso_of_isIso_app _
  intro W
  have hbij (α : MeetingTuple f a) :
      Function.Bijective ((yonedaCoverIntersectionHom f α.1).app W) :=
    (isIso_iff_bijective _).1 inferInstance
  rw [isIso_iff_bijective]
  constructor
  · intro x y hxy
    obtain ⟨α, x, rfl⟩ := sigma_ι_app_surjective _ _ x
    obtain ⟨β, y, rfl⟩ := sigma_ι_app_surjective _ _ y
    rw [printedInclusion_app_ι, printedInclusion_app_ι] at hxy
    have h := sigma_ι_app_eq (cechSummands f a) W hxy
    obtain rfl : α = β := Subtype.ext (congrArg Sigma.fst h)
    rw [(hbij α).1 (eq_of_heq (Sigma.mk.inj h).2)]
  · intro z
    obtain ⟨α, y, rfl⟩ := sigma_ι_app_surjective _ _ z
    obtain ⟨x, hx⟩ := (hbij ⟨α, W.unop, ⟨y⟩⟩).2 y
    exact ⟨_, (printedInclusion_app_ι f a ⟨α, W.unop, ⟨y⟩⟩ W x).trans (by rw [hx])⟩

/-- Degree `a` of the Čech nerve is `∐_α Y(U_{α 0} ×_V ⋯ ×_V U_{α a})`, over the tuples `α` that
meet. -/
def printedComparison (a : SimplexCategory) :
    ∐ printedSummands f a ≅ (cechNerveArrow f).cechNerve.obj (op a) :=
  asIso (printedInclusion f a) ≪≫ (asIso (cechNerveComparison f a) :
    ∐ cechSummands f a ≅ (cechNerveArrow f).cechNerve.obj (op a))

/-- On the summand `α`, the `k`-th component of `printedComparison` is `Y` of the `k`-th
projection followed by the coprojection of index `α k`. -/
@[reassoc (attr := simp)]
theorem ι_printedComparison_π (a : SimplexCategory) (α : MeetingTuple f a)
    (k : Fin (a.len + 1)) :
    Sigma.ι (printedSummands f a) α ≫ (printedComparison f a).hom ≫
        WidePullback.π (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom) k =
      yoneda.map (WidePullback.π (fun k => f (α.1 k)) k) ≫
        Sigma.ι (fun i => yoneda.obj (U i)) (α.1 k) := by
  simp only [printedComparison, printedInclusion, Iso.trans_hom, asIso_hom, Category.assoc,
    Sigma.ι_desc_assoc, ι_cechNerveComparison_π]
  exact yonedaCoverIntersectionHom_π_assoc f α.1 k _

/-- On the summand `α`, `printedComparison` followed by the augmentation is `Y` of the projection
`U_{α 0} ×_V ⋯ ×_V U_{α a} → V`. -/
@[reassoc (attr := simp)]
theorem ι_printedComparison_base (a : SimplexCategory) (α : MeetingTuple f a) :
    Sigma.ι (printedSummands f a) α ≫ (printedComparison f a).hom ≫
        WidePullback.base (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom) =
      yoneda.map (WidePullback.base fun k => f (α.1 k)) := by
  simp only [printedComparison, printedInclusion, Iso.trans_hom, asIso_hom, Category.assoc,
    Sigma.ι_desc_assoc, ι_cechNerveComparison_base]
  exact yonedaCoverIntersectionHom_base f α.1

/-- The printed comparison maps commute with the simplicial operators. -/
@[reassoc]
theorem printedComparison_naturality {a b : SimplexCategory} (θ : a ⟶ b) :
    (printedComparison f b).hom ≫ (cechNerveArrow f).cechNerve.map θ.op =
      printedMap f θ ≫ (printedComparison f a).hom := by
  have h : printedInclusion f b ≫ fibreProductFormMap f θ =
      printedMap f θ ≫ printedInclusion f a := by
    refine Sigma.hom_ext _ _ fun α => ?_
    simp only [printedInclusion, fibreProductFormMap, printedMap, Sigma.ι_desc,
      Sigma.ι_desc_assoc, Category.assoc]
    exact yonedaCoverIntersectionHom_cechSummandMap_assoc f θ.toOrderHom α.1 _
  simp only [printedComparison, Iso.trans_hom, asIso_hom, Category.assoc,
    cechNerveComparison_naturality]
  rw [reassoc_of% h]

/-- The printed Čech nerve `c_U`, as a simplicial object in presheaves: in degree `m`,
`∐_α Y(U_{α 0} ×_V ⋯ ×_V U_{α m})` over the tuples `α : [m] → I` that meet; the `k`-th face map
deletes `U_{α k}` and the `k`-th degeneracy map duplicates it (`printedMap_δ`, `printedMap_σ`). Only
the tuples that meet need a fibre product in `C`. A tuple meets if some object of `C` maps
compatibly to its members. For cartesian spaces this means a common point, as in the print; where
`C` has an initial object, a tuple with this fibre product is kept, which differs from the print as we read it.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iv), p. 10. -/
def printedCechNerve : SimplicialObject (Cᵒᵖ ⥤ Type v) where
  obj a := ∐ printedSummands f a.unop
  map θ := printedMap f θ.unop
  map_id a := by
    rw [← cancel_mono (printedComparison f a.unop).hom, ← printedComparison_naturality]
    simp only [Quiver.Hom.op_unop, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp]
  map_comp θ φ := by
    rw [← cancel_mono (printedComparison f _).hom, Category.assoc,
      ← printedComparison_naturality, ← printedComparison_naturality,
      ← printedComparison_naturality_assoc]
    simp only [Quiver.Hom.op_unop, CategoryTheory.Functor.map_comp]

/-- The simplicial isomorphism between the printed form and the Čech nerve of
`∐ᵢ Y(Uᵢ) → Y(V)`. -/
def printedCechNerveIso : printedCechNerve f ≅ (cechNerveArrow f).cechNerve :=
  NatIso.ofComponents (fun a => printedComparison f a.unop)
    fun θ => (printedComparison_naturality f θ.unop).symm

/-- When the tuples that meet have fibre products `U_{α 0} ×_V ⋯ ×_V U_{α m}` in `C`,
`Presheaf.cechNerve f` is isomorphic, as a simplicial presheaf, to the printed form: in degree `m`
and at every object, `∐_α Y(U_{α 0} ×_V ⋯ ×_V U_{α m})` over these tuples, with faces deleting and
degeneracies duplicating an index. -/
def cechNerveIsoPrinted : cechNerve f ≅ ((printedCechNerve f).flip : Cᵒᵖ ⥤ SSet.{v}) :=
  (flipFunctor _ _ _).mapIso (printedCechNerveIso f).symm

/-- The printed augmentation `i_{U,V} : c_U → Y_V`: in degree `m`, on the summand `α`, `Y` of
`U_{α 0} ×_V ⋯ ×_V U_{α m} → V`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(iv), p. 10. -/
def printedAugmentation :
    printedCechNerve f ⟶ (SimplicialObject.const _).obj (yoneda.obj V) where
  app a := Sigma.desc fun α : MeetingTuple f a.unop =>
    yoneda.map (WidePullback.base fun k => f (α.1 k))
  naturality a b θ := Sigma.hom_ext _ _ fun α => by
    simp only [printedCechNerve, printedMap, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc,
      Functor.const_obj_map, ← Functor.map_comp]
    rw [coverIntersectionMap_base]
    exact (Category.comp_id _).symm

/-- `printedComparison` carries the printed augmentation to the augmentation of the Čech nerve. -/
theorem printedComparison_base (a : SimplexCategory) :
    (printedComparison f a).hom ≫
        WidePullback.base (fun _ : Fin (a.len + 1) => (cechNerveArrow f).hom) =
      Sigma.desc fun α : MeetingTuple f a =>
        yoneda.map (WidePullback.base fun k => f (α.1 k)) :=
  Sigma.hom_ext _ _ fun α =>
    (ι_printedComparison_base f a α).trans (Sigma.ι_desc (fun α : MeetingTuple f a =>
      yoneda.map (WidePullback.base fun k => f (α.1 k))) α).symm

/-- `Presheaf.cechNerveAugmentation f` is the flip of the printed augmentation, carried along
`printedCechNerveIso`: on the summand `α` it is `Y` of `U_{α 0} ×_V ⋯ ×_V U_{α m} → V`. -/
theorem cechNerveAugmentation_eq_printed :
    cechNerveAugmentation f = (flipFunctor _ _ _).map
      ((printedCechNerveIso f).inv ≫ printedAugmentation f) := by
  apply NatTrans.ext
  funext W
  apply NatTrans.ext
  funext a
  have key : (printedComparison f a.unop).inv ≫
      (Sigma.desc fun α : MeetingTuple f a.unop =>
        yoneda.map (WidePullback.base fun k => f (α.1 k))) =
      WidePullback.base (fun _ : Fin (a.unop.len + 1) => (cechNerveArrow f).hom) :=
    (congrArg ((printedComparison f a.unop).inv ≫ ·)
      (printedComparison_base f a.unop).symm).trans (Iso.inv_hom_id_assoc _ _)
  exact (NatTrans.congr_app key W).symm

end Printed

end CategoryTheory.Presheaf
